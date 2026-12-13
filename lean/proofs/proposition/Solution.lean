import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

private theorem twinCenter_mod_six {n : ℕ} (hn : 5 ≤ n)
    (lower : Nat.Prime (n - 1)) (upper : Nat.Prime (n + 1)) : n % 6 = 0 := by
  have exclude {a p : ℕ} (ha : Nat.Prime a) (hp : 2 ≤ p) (hlt : p < a) :
      a % p ≠ 0 := by
    intro hz
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hz) hp hlt ha
  have h₂ := exclude lower (p := 2) (by decide) (by omega)
  have h₃ := exclude lower (p := 3) (by decide) (by omega)
  have h₄ := exclude upper (p := 3) (by decide) (by omega)
  have hr : n % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 6 <;> omega

private def permittedWindow (start size : ℕ) : Prop :=
  ∀ i : Fin size,
    let k := 6 * (start + (i : ℕ)) + 1
    5 ≤ k → Nat.Prime (k + 4) ∧ Nat.Prime (k + 6) ∧ Nat.Prime (2 * k + 3) ∧
      Nat.Prime (2 * k + 5) ∧ Nat.Prime (3 * k + 4) → k = 13 ∨ k = 1273

private theorem windowsJoin {start m n : ℕ}
    (hl : permittedWindow start m) (hr : permittedWindow (start + m) n) :
    permittedWindow start (m + n) := by
  intro i
  by_cases hi : (i : ℕ) < m
  · exact hl ⟨i, hi⟩
  · have heq : start + m + ((i : ℕ) - m) = start + (i : ℕ) := by omega
    simpa only [heq] using hr ⟨(i : ℕ) - m, by have := i.isLt; omega⟩

private theorem windowFrom0 : permittedWindow 0 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom16 : permittedWindow 16 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom32 : permittedWindow 32 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom48 : permittedWindow 48 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom64 : permittedWindow 64 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom80 : permittedWindow 80 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom96 : permittedWindow 96 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom112 : permittedWindow 112 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom128 : permittedWindow 128 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom144 : permittedWindow 144 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom160 : permittedWindow 160 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom176 : permittedWindow 176 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom192 : permittedWindow 192 16 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem windowFrom208 : permittedWindow 208 5 := by
  intro i
  have bound := i.isLt
  interval_cases value : (i : ℕ) <;> norm_num [value]

private theorem verifiedWindow : permittedWindow 0 213 := by
  have first : permittedWindow 0 64 :=
    windowsJoin (windowsJoin windowFrom0 windowFrom16)
      (windowsJoin windowFrom32 windowFrom48)
  have second : permittedWindow 64 64 :=
    windowsJoin (windowsJoin windowFrom64 windowFrom80)
      (windowsJoin windowFrom96 windowFrom112)
  have last : permittedWindow 128 85 :=
    windowsJoin (windowsJoin (windowsJoin windowFrom128 windowFrom144)
      (windowsJoin windowFrom160 windowFrom176))
      (windowsJoin windowFrom192 windowFrom208)
  exact windowsJoin (windowsJoin first second) last

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by norm_num [strictDoubleTwinPrimeEye], by norm_num [strictDoubleTwinPrimeEye], ?_⟩
  rintro k hk hbound ⟨n₂, _, hn₂, h₁, h₂, _, _, h₃, h₄, _, h₅⟩
  have hmod₁ := twinCenter_mod_six (n := k + 5) (by omega) h₁ h₂
  have hmod₂ := twinCenter_mod_six (n := n₂) (by rcases hn₂ with h | h <;> omega) h₃ h₄
  have heq : n₂ = 2 * k + 4 := by rcases hn₂ with h | h <;> omega
  let i : Fin 213 := ⟨k / 6, by omega⟩
  have hi : 6 * (0 + (i : ℕ)) + 1 = k := by dsimp [i]; omega
  have hw := verifiedWindow i
  dsimp only at hw
  rw [hi] at hw
  apply hw hk
  refine ⟨?_, h₂, ?_, ?_, ?_⟩
  · convert h₁ using 1; omega
  · convert h₃ using 1; omega
  · convert h₄ using 1; omega
  · convert h₅ using 1; omega
