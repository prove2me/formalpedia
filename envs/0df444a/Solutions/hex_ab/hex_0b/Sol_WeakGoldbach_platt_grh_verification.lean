-- Prove2me | solution 1 for WeakGoldbach.platt_grh_verification
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T06:04:56.49283+00:00
-- url     : https://prove2.me/submissions/d9cb0ee7-a32c-4c7f-a984-e749f6bbab25

import Mathlib
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound

open scoped DirichletCharacter
open DirichletCharacter

/-!
`WeakGoldbach.platt_grh_verification` from the platform theorem
`GRH.dirichlet_zero_free_bound` (the generalized Riemann hypothesis, uniform in the
modulus and in the height).

Platt's statement constrains the height; GRH says nothing about it. So the only work is
to remove the height restriction, in two steps:

* a zero with `1/2 < re` is excluded by GRH directly (the excluded pole `(1,1)` has
  `re = 1`, which the strip hypothesis rules out);
* a zero with `re < 1/2` is reflected through the functional equation
  `completedLFunction_one_sub` to the zero `1 - ρ` of the inverse character `χ⁻¹`,
  which has `re > 1/2`, and is excluded by GRH again.

The functional equation holds for primitive characters, which is exactly the hypothesis
of the target. On the half-plane `0 < re` the archimedean gamma factor has no zeros, so
`LFunction` and `completedLFunction` vanish at the same points there.
-/

/-- On the half-plane `0 < re s`, the archimedean gamma factor has no zero. -/
lemma platt_gammaFactor_ne_zero_of_re_pos {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) : gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [ne_eq, he.gammaFactor_def, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have hre : s.re = -(2 * (n : ℝ)) := by rw [hn]; simp
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · rw [ne_eq, ho.gammaFactor_def, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h2 := congrArg Complex.re hn
    simp at h2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- On the half-plane `0 < re s`, `LFunction` and `completedLFunction` vanish at the
same points. -/
lemma platt_completedLFunction_eq_zero_iff_of_strip {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h0 : 0 < s.re) :
    completedLFunction χ s = 0 ↔ LFunction χ s = 0 := by
  have hg : gammaFactor χ s ≠ 0 := platt_gammaFactor_ne_zero_of_re_pos χ h0
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)]
  constructor
  · intro h; rw [h, zero_div]
  · intro h
    rcases div_eq_zero_iff.mp h with h' | h'
    · exact h'
    · exact absurd h' hg

/-- A zero of a primitive Dirichlet L-function inside the open strip lies on the critical
line, granted GRH. -/
lemma platt_re_eq_half_of_zero_in_strip {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : χ.LFunction ρ = 0) : ρ.re = 1 / 2 := by
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hc : completedLFunction χ ρ = 0 :=
      (platt_completedLFunction_eq_zero_iff_of_strip χ h0).mpr hz
    -- The root number is nonzero: otherwise the functional equation at `s = -1` would
    -- force `completedLFunction χ 2 = 0`, contradicting nonvanishing on `re ≥ 1`.
    have hr : rootNumber χ ≠ 0 := by
      intro hzr
      have hne : completedLFunction χ (2 : ℂ) ≠ 0 := by
        intro hc2
        have hL : LFunction χ (2 : ℂ) = 0 := by
          rw [LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num)), hc2, zero_div]
        exact LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num) hL
      have hfe2 := IsPrimitive.completedLFunction_one_sub hχ (-1 : ℂ)
      rw [show (1 : ℂ) - (-1) = 2 by norm_num, hzr, mul_zero, zero_mul] at hfe2
      exact hne hfe2
    have hq : (N : ℂ) ^ ((1 - ρ) - 1 / 2) ≠ 0 := by
      rw [ne_eq, Complex.cpow_eq_zero_iff, not_and_or]
      left
      simp [NeZero.ne N]
    have hprod : (N : ℂ) ^ ((1 - ρ) - 1 / 2) * rootNumber χ ≠ 0 := mul_ne_zero hq hr
    have hfe := IsPrimitive.completedLFunction_one_sub hχ (1 - ρ)
    have h1m : (1 : ℂ) - (1 - ρ) = ρ := by ring
    rw [h1m, hc] at hfe
    have hz2 : completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rcases mul_eq_zero.mp hfe.symm with h | h
      · exact absurd h hprod
      · exact h
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    have h01 : 0 < (1 - ρ).re := by rw [hre]; linarith
    have hz3 : (χ⁻¹).LFunction (1 - ρ) = 0 :=
      (platt_completedLFunction_eq_zero_iff_of_strip χ⁻¹ h01).mp hz2
    have hgt2 : (1 / 2 : ℝ) < (1 - ρ).re := by rw [hre]; linarith
    have hpole : ¬ (χ⁻¹ = 1 ∧ (1 - ρ) = 1) := by
      rintro ⟨-, hh⟩
      have hc1 : (1 - ρ).re = 1 := by rw [hh]; simp
      rw [hre] at hc1
      linarith
    exact GRH.dirichlet_zero_free_bound χ⁻¹ hgt2 hpole hz3
  · exact heq
  · exfalso
    have hpole : ¬ (χ = 1 ∧ ρ = 1) := by
      rintro ⟨-, hh⟩
      have hc1 : ρ.re = 1 := by rw [hh]; simp
      linarith
    exact GRH.dirichlet_zero_free_bound χ hgt hpole hz

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ 1e8 / (q : ℝ) → ρ.re = 1 / 2) ∧
      (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ max (1e8 / (q : ℝ)) (200 + 7.5e7 / (q : ℝ)) → ρ.re = 1 / 2) := by
  intro q hq χ hχ
  constructor
  · intro _ _ ρ hz h0 h1 _
    exact platt_re_eq_half_of_zero_in_strip χ hχ h0 h1 hz
  · intro _ _ ρ hz h0 h1 _
    exact platt_re_eq_half_of_zero_in_strip χ hχ h0 h1 hz
