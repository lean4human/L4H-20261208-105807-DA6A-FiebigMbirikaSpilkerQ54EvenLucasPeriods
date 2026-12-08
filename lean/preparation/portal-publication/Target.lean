import Mathlib

/-- The consecutive terms of the recurrence for `q = 1` modulo `m`. -/
def lucasPair {m : ℕ} (p a b : ZMod m) : ℕ → ZMod m × ZMod m
  | 0 => (a, b)
  | n + 1 =>
    let (x, y) := lucasPair p a b n
    (y, p * y - x)

/-- The least positive return of the initial pair, as in Definition 2.7. -/
noncomputable def lucasPeriod {m : ℕ} (p a b : ZMod m) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ lucasPair p a b r = (a, b)}

/-- The least positive zero of the companion sequence when a positive zero exists. -/
noncomputable def lucasVEntry {m : ℕ} (p : ZMod m) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ (lucasPair p 2 p r).1 = 0}

/-- Fiebig–Mbirika–Spilker, Question 5.4, with the exact values at modulus four. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℤ) (m : ℕ), Even p → Even m → 2 < m →
    p ≠ 0 → p ≠ 2 → p ≠ -2 →
    let P : ZMod m := p
    ((∃ r : ℕ, 0 < r ∧ (lucasPair P 2 P r).1 = 0) →
      (lucasPeriod P 0 1 = lucasPeriod P 2 P ↔ ¬ (m = 4 ∧ (4 : ℤ) ∣ p))) ∧
    ((m = 4 ∧ (4 : ℤ) ∣ p) →
      lucasVEntry P = 1 ∧ lucasPeriod P 0 1 = 4 ∧ lucasPeriod P 2 P = 2)
