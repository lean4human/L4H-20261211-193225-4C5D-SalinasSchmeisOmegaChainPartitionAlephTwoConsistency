import Mathlib

def wishpool_target_prop : Prop :=
  let isEmpty := fun {V : Type} (mem : V → V → Prop) (a : V) =>
    ∀ x, ¬ mem x a
  let subset := fun {V : Type} (mem : V → V → Prop) (a b : V) =>
    ∀ x, mem x a → mem x b
  let unorderedPair := fun {V : Type} (mem : V → V → Prop) (p a b : V) =>
    ∀ x, mem x p ↔ x = a ∨ x = b
  let orderedPair := fun {V : Type} (mem : V → V → Prop) (p a b : V) =>
    ∃ s t, unorderedPair mem s a a ∧ unorderedPair mem t a b ∧ unorderedPair mem p s t
  let relates := fun {V : Type} (mem : V → V → Prop) (r x y : V) =>
    ∃ p, mem p r ∧ orderedPair mem p x y
  let isSuccessor := fun {V : Type} (mem : V → V → Prop) (s a : V) =>
    ∀ x, mem x s ↔ mem x a ∨ x = a
  let assign := fun {V : Type} (env : ℕ → V) (i : ℕ) (a : V) (j : ℕ) =>
    if j = i then a else env j
  let firstOrder := fun {V : Type} (mem : V → V → Prop) (p : (ℕ → V) → Prop) =>
    ∀ closed : ((ℕ → V) → Prop) → Prop,
      (∀ i j : ℕ, closed (fun env : ℕ → V => env i = env j)) →
      (∀ i j : ℕ, closed (fun env : ℕ → V => mem (env i) (env j))) →
      (∀ q, closed q → closed (fun env => ¬ q env)) →
      (∀ q r, closed q → closed r → closed (fun env => q env ∧ r env)) →
      (∀ (i : ℕ) q, closed q → closed (fun env => ∃ a : V, q (assign env i a))) →
      closed p
  let isZfc := fun {V : Type} (mem : V → V → Prop) =>
    (∀ a b, (∀ x, mem x a ↔ mem x b) → a = b) ∧
    (∃ a, isEmpty mem a) ∧
    (∀ a b, ∃ p, unorderedPair mem p a b) ∧
    (∀ a, ∃ u, ∀ x, mem x u ↔ ∃ b, mem b a ∧ mem x b) ∧
    (∀ a, ∃ p, ∀ x, mem x p ↔ subset mem x a) ∧
    (∃ a, (∃ e, mem e a ∧ isEmpty mem e) ∧
      ∀ x, mem x a → ∃ s, mem s a ∧ isSuccessor mem s x) ∧
    (∀ a, (∃ x, mem x a) → ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a) ∧
    (∀ (p : (ℕ → V) → Prop) (env : ℕ → V) (a : V), firstOrder mem p →
      ∃ b, ∀ x, mem x b ↔ mem x a ∧ p (assign env 0 x)) ∧
    (∀ (p : (ℕ → V) → Prop) (env : ℕ → V) (a : V), firstOrder mem p →
      (∀ x, mem x a → ∃! y, p (assign (assign env 0 x) 1 y)) →
      ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ p (assign (assign env 0 x) 1 y)) ∧
    (∀ a, (∀ x, mem x a → ∃ y, mem y x) →
      ∃ g, ∀ x, mem x a →
        ∃ y, mem y x ∧ relates mem g x y ∧ (∀ z, relates mem g x z → z = y))
  let bijectionOn := fun {V : Type} (mem : V → V → Prop) (f a b : V) =>
    (∀ x, mem x a → ∃! y, mem y b ∧ relates mem f x y) ∧
    (∀ y, mem y b → ∃! x, mem x a ∧ relates mem f x y)
  let isOrdinal := fun {V : Type} (mem : V → V → Prop) (a : V) =>
    (∀ x, mem x a → subset mem x a) ∧
    (∀ x y, mem x a → mem y a → x = y ∨ mem x y ∨ mem y x)
  let isCardinal := fun {V : Type} (mem : V → V → Prop) (a : V) =>
    isOrdinal mem a ∧ ∀ b, mem b a → ¬ ∃ f, bijectionOn mem f a b
  let isInfiniteLimit := fun {V : Type} (mem : V → V → Prop) (a : V) =>
    isOrdinal mem a ∧ (∃ x, mem x a) ∧
      ∀ x, mem x a → ∃ s, mem s a ∧ isSuccessor mem s x
  let isOmega := fun {V : Type} (mem : V → V → Prop) (a : V) =>
    isInfiniteLimit mem a ∧ ∀ b, mem b a → ¬ isInfiniteLimit mem b
  let nextCardinal := fun {V : Type} (mem : V → V → Prop) (a b : V) =>
    isCardinal mem b ∧ mem a b ∧ ∀ c, mem c b → mem a c → ¬ isCardinal mem c
  let isPartialOrder := fun {V : Type} (mem : V → V → Prop) (a r : V) =>
    (∀ x, mem x a → relates mem r x x) ∧
    (∀ x y, mem x a → mem y a → relates mem r x y → relates mem r y x → x = y) ∧
    (∀ x y z, mem x a → mem y a → mem z a →
      relates mem r x y → relates mem r y z → relates mem r x z)
  let withoutMaximal := fun {V : Type} (mem : V → V → Prop) (a r : V) =>
    ∀ x, mem x a → ∃ y, mem y a ∧ relates mem r x y ∧ x ≠ y
  let partitions := fun {V : Type} (mem : V → V → Prop) (omega a r : V) =>
    ∃ d,
      (∀ x, mem x a → ∃! c, mem c d ∧ mem x c) ∧
      ∀ c, mem c d → subset mem c a ∧
        ∃ f, bijectionOn mem f omega c ∧
          ∀ i j x y, mem i omega → mem j omega → mem x c → mem y c →
            relates mem f i x → relates mem f j y →
            ((i = j ∨ mem i j) ↔ relates mem r x y)
  let reflects := fun {V : Type} (mem : V → V → Prop) (omega k : V) =>
    ∀ a r, isPartialOrder mem a r → withoutMaximal mem a r →
      (∀ s, subset mem s a → withoutMaximal mem s r →
        (∃ b f, mem b k ∧ bijectionOn mem f s b) → partitions mem omega s r) →
      partitions mem omega a r
  let leastReflects := fun {V : Type} (mem : V → V → Prop) (omega k : V) =>
    isCardinal mem k ∧ reflects mem omega k ∧
      ∀ j, mem j k → isCardinal mem j → ¬ reflects mem omega j
  (∃ (V : Type) (mem : V → V → Prop), isZfc mem) →
    ∃ (V : Type) (mem : V → V → Prop), isZfc mem ∧
      ∃ omega k₁ k₂, isOmega mem omega ∧ nextCardinal mem omega k₁ ∧
        nextCardinal mem k₁ k₂ ∧ leastReflects mem omega k₂
