-- Prove2me | solution 1 for Young.Hybrid.lfun_fe
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:34.963076+00:00
-- url     : https://prove2.me/submissions/5979f8b7-210a-44ec-82e9-f8a9ff332ad7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ad.hex_f8.Thm_Young_Hybrid_rootNumber_mul_inv
import Mathlib

/-!
# The asymmetric functional equation (4.41) (Theorem 1.5, stage B)

For a primitive even Dirichlet character `χ` mod `N` and `Re s > 0`:
`L(1 - s - ir, χ) L(1 - s + ir, χ̄) = N^{2s-1} γ_s(r) L(s + ir, χ̄) L(s - ir, χ)` (`lfun_fe`),
with `γ_s` Young's gamma factor (4.4) (`gammaFac`).

The proof applies Mathlib's functional equation `completedLFunction_one_sub` to `χ` at `s + ir` and
to `χ̄` at `s - ir`. The root numbers multiply to `1` (`rootNumber_mul_inv`): applying the
functional equation twice returns `Λ(2, χ)`, which is not zero.
-/

open Complex DirichletCharacter

namespace Young.Hybrid

variable {N : ℕ} [NeZero N]

theorem isPrimitive_inv {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold IsPrimitive at *; rwa [conductor_inv]

theorem even_inv {χ : DirichletCharacter ℂ N} (hχ : χ.Even) : χ⁻¹.Even := by
  unfold DirichletCharacter.Even at *
  rw [MulChar.inv_apply_eq_inv', hχ, inv_one]





theorem LFunction_eq_div_Gammaℝ {χ : DirichletCharacter ℂ N} (hχ : χ.Even) (s : ℂ)
    (h : s ≠ 0 ∨ N ≠ 1) : LFunction χ s = completedLFunction χ s / Gammaℝ s := by
  rw [LFunction_eq_completed_div_gammaFactor χ s h, hχ.gammaFactor_def]





end Young.Hybrid



open Complex DirichletCharacter
open Young
open Young.Hybrid
variable {N : ℕ} [NeZero N]

/-- **The asymmetric functional equation (4.41)**: for `χ` primitive and even mod `N`,
`Re s > 0`, and `N ≠ 1` or `Re s ≠ 1`:
`L(1 - s - ir, χ) L(1 - s + ir, χ̄) = N^{2s-1} γ_s(r) L(s + ir, χ̄) L(s - ir, χ)`. -/
theorem solution {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (he : χ.Even) {s : ℂ}
    (hs : 0 < s.re) (hN : N ≠ 1 ∨ s.re ≠ 1) (r : ℝ) :
    LFunction χ (1 - s - r * I) * LFunction χ⁻¹ (1 - s + r * I) =
      (N : ℂ) ^ (2 * s - 1) * gammaFac s r *
        (LFunction χ⁻¹ (s + r * I) * LFunction χ (s - r * I)) := by
  set a := s + r * I
  set b := s - r * I
  have ha : 0 < a.re := by simp [a]; exact hs
  have hb : 0 < b.re := by simp [b]; exact hs
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have hb0 : b ≠ 0 := fun h ↦ by rw [h] at hb; simp at hb
  have e1 : 1 - s - r * I = 1 - a := by simp only [a]; ring
  have e2 : 1 - s + r * I = 1 - b := by simp only [b]; ring
  have n1 : 1 - a ≠ 0 ∨ N ≠ 1 := by
    rcases hN with h | h
    · exact Or.inr h
    · left; intro h'; apply h; have := congrArg re h'; simp [a] at this; linarith
  have n2 : 1 - b ≠ 0 ∨ N ≠ 1 := by
    rcases hN with h | h
    · exact Or.inr h
    · left; intro h'; apply h; have := congrArg re h'; simp [b] at this; linarith
  have hei := even_inv he
  rw [e1, e2, LFunction_eq_div_Gammaℝ he _ n1, LFunction_eq_div_Gammaℝ hei _ n2,
    hχ.completedLFunction_one_sub, (isPrimitive_inv hχ).completedLFunction_one_sub, inv_inv]
  have La : completedLFunction χ⁻¹ a = LFunction χ⁻¹ a * Gammaℝ a := by
    rw [LFunction_eq_div_Gammaℝ hei a (Or.inl ha0), div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos ha)]
  have Lb : completedLFunction χ b = LFunction χ b * Gammaℝ b := by
    rw [LFunction_eq_div_Gammaℝ he b (Or.inl hb0), div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hb)]
  rw [La, Lb]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : (N : ℂ) ^ (a - 1 / 2) * (N : ℂ) ^ (b - 1 / 2) = (N : ℂ) ^ (2 * s - 1) := by
    rw [← cpow_add _ _ hNc]; congr 1; simp only [a, b]; ring
  have hε := rootNumber_mul_inv hχ
  have hg : gammaFac s r = Gammaℝ a * Gammaℝ b / (Gammaℝ (1 - b) * Gammaℝ (1 - a)) := by
    rw [gammaFac, ← e1, ← e2]
  rw [hg, ← hp]
  linear_combination (↑N ^ (a - 1 / 2) * ↑N ^ (b - 1 / 2) * LFunction χ⁻¹ a * Gammaℝ a *
    LFunction χ b * Gammaℝ b * (Gammaℝ (1 - a))⁻¹ * (Gammaℝ (1 - b))⁻¹) * hε
