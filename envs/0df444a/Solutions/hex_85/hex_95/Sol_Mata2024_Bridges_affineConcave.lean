-- Prove2me | solution 1 for Mata2024.Bridges.affineConcave
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:10:12.532482+00:00
-- url     : https://prove2.me/submissions/75e78b8d-9715-4334-9cdd-6528c7a70258

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hf : ConcaveOn ℝ (Ici 0) f)
    (hs : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x)) :
    let A := fun x : ℝ => if x ≤ 0 then β*x + f 0 else f x
    ConcaveOn ℝ univ A ∧ ∀ x y, x ≤ y → 0 ≤ A y-A x ∧ A y-A x ≤ β*(y-x) := by
  let A (x : ℝ) := if x ≤ 0 then β*x + f 0 else f x
  have hAn (x : ℝ) (hx : x ≤ 0) : A x = β*x + f 0 := if_pos hx
  have hAp (x : ℝ) (hx : 0 ≤ x) : A x = f x := by
    rcases hx.eq_or_lt with he | hp
    · simp [← he,A]
    · exact if_neg hp.not_ge
  have hSlope (x y : ℝ) (hxy : x ≤ y) : 0 ≤ A y-A x ∧ A y-A x ≤ β*(y-x) := by
    by_cases hx : 0 ≤ x
    · simpa only [hAp _ hx,hAp _ (hx.trans hxy)] using hs x hx y hxy
    by_cases hy : y ≤ 0
    · rw [hAn _ (hxy.trans hy),hAn _ hy]
      constructor <;> nlinarith [mul_nonneg hβ (sub_nonneg.mpr hxy)]
    · have hY := (lt_of_not_ge hy).le
      rw [hAn _ (le_of_not_ge hx),hAp _ hY]
      obtain ⟨hl,hu⟩ := hs 0 le_rfl y hY
      constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ (le_of_not_ge hx)]
  refine ⟨(concaveOn_iff_slope_anti_adjacent).mpr ⟨convex_univ,?_⟩,hSlope⟩
  intro x y z _ _ hxy hyz
  change (A z-A y)/(z-y) ≤ (A y-A x)/(y-x)
  by_cases hx : 0 ≤ x
  · rw [hAp x hx,hAp y (hx.trans hxy.le),hAp z (hx.trans (hxy.trans hyz).le)]
    exact hf.slope_anti_adjacent hx (hx.trans (hxy.trans hyz).le) hxy hyz
  by_cases hy : y ≤ 0
  · have H := (div_le_iff₀ (sub_pos.mpr hyz)).mpr (hSlope y z hyz.le).2
    have H' : (A y-A x)/(y-x) = β := by
      rw [hAn _ (le_of_not_ge hx),hAn _ hy]
      apply (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mpr
      ring
    exact H.trans_eq H'.symm
  · have hy' : 0 < y := lt_of_not_ge hy
    have hPos : 0 < z := hy'.trans hyz
    have hc := hf.slope_anti_adjacent (show 0 ∈ Ici (0:ℝ) by simp) hPos.le hy' hyz
    rw [hAp y hy'.le,hAp z hPos.le,hAn _ (le_of_not_ge hx)]
    refine hc.trans ?_
    have hUP := (hs 0 le_rfl y hy'.le).2
    have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    apply (div_le_div_iff₀ (sub_pos.mpr hy') (sub_pos.mpr hxy)).mpr
    have hp := mul_le_mul_of_nonneg_right hUP hx'
    simp only [sub_zero] at hp ⊢
    nlinarith
