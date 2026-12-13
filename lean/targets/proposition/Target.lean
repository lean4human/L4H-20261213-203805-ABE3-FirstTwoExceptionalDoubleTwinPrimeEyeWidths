import Mathlib.Data.Nat.Prime.Defs

def strictDoubleTwinPrimeEye (k n₁ n₂ : ℕ) : Prop :=
  k < n₁ ∧ (n₂ = n₁ + k + 1 ∨ n₂ + 1 = n₁ + k) ∧
    Nat.Prime (n₁ - 1) ∧ Nat.Prime (n₁ + 1) ∧ Nat.Prime (n₁ - k) ∧
    Nat.Prime (n₁ + k) ∧ Nat.Prime (n₂ - 1) ∧ Nat.Prime (n₂ + 1) ∧
    Nat.Prime (n₂ - k) ∧ Nat.Prime (n₂ + k)

def wishpool_target_prop : Prop :=
  strictDoubleTwinPrimeEye 13 18 30 ∧ strictDoubleTwinPrimeEye 1273 1278 2550 ∧
    ∀ k : ℕ, 5 ≤ k → k ≤ 1273 →
      (∃ n₂, strictDoubleTwinPrimeEye k (k + 5) n₂) → k = 13 ∨ k = 1273
