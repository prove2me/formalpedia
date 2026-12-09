-- Prove2me | solution 1 for Noba2021.Bridges.compactTaylorFromDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:29:03.240683+00:00
-- url     : https://prove2.me/submissions/7c6f8441-163f-4ee0-962f-05faaf1b31f6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ca.hex_49.Thm_Noba2021_Bridges_densityCompactLipschitz
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem solution (w d e : ℝ → ℝ) (h : Cline2 w d e) (l u : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      |w y-w x-d x*(y-x)| ≤ C*(y-x)^2 := by
  obtain ⟨C,hC,hD⟩ := Noba2021.Bridges.densityCompactLipschitz d e h.2.2.2 l u hl
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  let S := uIcc x y
  let f (z : ℝ) := w z-d x*(z-x)
  have hxy : S ⊆ Icc l u := by
    intro z hz
    exact ⟨(le_min hx.1 hy.1).trans hz.1,hz.2.trans (max_le hx.2 hy.2)⟩
  have hsub (z : ℝ) (hz : z∈S) : |z-x| ≤ |y-x| := by
    change z∈uIcc x y at hz
    rcases le_total x y with hxy|hyx
    · rw [uIcc_of_le hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [hz.2]
    · rw [uIcc_of_ge hyx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith [hz.1]
  have HD (z : ℝ) (hz : z∈S) : HasDerivWithinAt f (d z-d x) S z := by
    have H := h.2.2.1 z (hl.trans_le (hxy hz).1)
    have H' := ((hasDerivAt_id z).sub_const x).const_mul (d x)
    change HasDerivWithinAt (w - fun y => d x*(y-x)) (d z-d x) S z
    simpa only [id_eq,mul_one] using (H.sub H').hasDerivWithinAt
  have HB (z : ℝ) (hz : z∈S) : ‖d z-d x‖ ≤ C*|y-x| := by
    rw [Real.norm_eq_abs]
    exact (hD x hx z (hxy hz)).trans (mul_le_mul_of_nonneg_left (hsub z hz) hC)
  have H := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le HD HB
    (left_mem_uIcc : x∈S) (right_mem_uIcc : y∈S)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
  have H₁ : f y-f x=w y-w x-d x*(y-x) := by unfold f; ring
  rwa [H₁,mul_assoc,← sq,sq_abs] at H
