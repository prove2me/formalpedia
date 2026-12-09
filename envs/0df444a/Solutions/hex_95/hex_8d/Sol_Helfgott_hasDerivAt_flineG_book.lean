-- Prove2me | solution 1 for Helfgott.hasDerivAt_flineG_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:14:26.081439+00:00
-- url     : https://prove2.me/submissions/b2f2a049-6027-4ee5-a790-775d6b2131b3

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
import Theorems.hex_2e.hex_a2.Thm_Helfgott_integrable_exp_neg_abs_book
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap
open Helfgott

/-- Continuous functions with `‖g x‖ ≤ C e^{−c|x|}` are in `L¹ ∩ L²`. -/
theorem integrable_memLp_of_exp {g : ℝ → ℂ} (hg : Continuous g) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖g x‖ ≤ C * Real.exp (-(c * |x|))) : Integrable g ∧ MemLp g 2 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg (g 0)).trans (hb 0); simp at this; exact this
  refine ⟨((integrable_exp_neg_abs_book hc).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs_book (c := 2 * c) (by linarith)).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := hb x
  have h0 := norm_nonneg (g x)
  have : (C * Real.exp (-(c * |x|))) ^ 2 = C ^ 2 * Real.exp (-(2 * c * |x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  nlinarith [pow_le_pow_left₀ h0 h 2]

variable {φ : ℝ → ℂ} {C c : ℝ}

theorem norm_smul_PhiG_le (hp : PlancherelData φ C c) (x : ℝ) :
    ‖x • PhiG φ x‖ ≤ (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have hc := hp.c_pos
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hp.bound x
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hp.bound 0); simp at this; exact this
  have h2 : |x| ≤ 2 / c * Real.exp ((c / 2) * |x|) := by
    have := Real.add_one_le_exp ((c / 2) * |x|)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [abs_nonneg x]
  have h3 : Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|)) = Real.exp (-((c / 2) * |x|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ‖PhiG φ x‖ ≤ (2 / c * Real.exp ((c / 2) * |x|)) * (C * Real.exp (-(c * |x|))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = (2 * C / c) * (Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|))) := by ring
    _ = _ := by rw [h3]

theorem integrable_smul_PhiG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    Integrable fun x : ℝ => x • PhiG φ x :=
  (integrable_memLp_of_exp (continuous_id.smul hp.cont) (half_pos hp.c_pos) (norm_smul_PhiG_le hp)).1

theorem integrable_PhiG (hp : PlancherelData φ C c) : Integrable (PhiG φ) :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).1

theorem memLp_PhiG (hp : PlancherelData φ C c) : MemLp (PhiG φ) 2 :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).2

theorem solution (hp : PlancherelData φ C c) (t : ℝ) :
    HasDerivAt (flineG φ) (flineDG φ t) t := by
  have h := Real.hasDerivAt_fourier (integrable_PhiG hp) (integrable_smul_PhiG hp) (t / (2 * π))
  have h2 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  exact h.scomp t h2
