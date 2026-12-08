-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:26:42.270325+00:00
-- url     : https://prove2.me/submissions/71379dbd-6e0d-4291-b687-807efd2a030a

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hf : ∀ x > 0, 0 ≤ f x)
    (hI : IntegrableOn (fun x => Real.exp (-a*x)*f x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-b*x)*f x) (Ioi R) ∧
    (∫ x in Ioi R, Real.exp (-b*x)*f x) ≤
      Real.exp (-(b-a)*R)*(∫ x in Ioi (0 : ℝ), Real.exp (-a*x)*f x) := by
  let G := fun x => Real.exp (-a*x)*f x
  let B := Real.exp (-(b-a)*R)
  let H := fun x => Real.exp (-b*x)*f x
  have hscale : IntegrableOn G (Ioi R) := hI.mono_set (Ioi_subset_Ioi hR)
  have he (x : ℝ) : H x = Real.exp (-(b-a)*x)*G x := by
    rw [show -(b-a)*x = -b*x+a*x by ring]
    dsimp [H,G]
    rw [← mul_assoc,← Real.exp_add,show -b*x+a*x+(-a*x) = -b*x by ring]
  have hB (x : ℝ) (hx : x ∈ Ioi R) : H x ≤ B*G x := by
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.le (neg_nonpos.mpr (sub_nonneg.mpr hab))))
      (mul_nonneg (Real.exp_nonneg _) (hf x (hR.trans_lt hx)))
  have hM : AEStronglyMeasurable H (volume.restrict (Ioi R)) := by
    rw [show H = (fun x => Real.exp (-(b-a)*x)*G x) from funext he]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hscale.aestronglyMeasurable
  have hi : IntegrableOn H (Ioi R) := (hscale.const_mul B).mono' hM
    ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf x (hR.trans_lt hx)))]
      exact hB x hx))
  refine ⟨hi,?_⟩
  have hInt := setIntegral_mono_on hi (hscale.const_mul B) measurableSet_Ioi hB
  rw [integral_const_mul] at hInt
  exact hInt.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hI
    ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => mul_nonneg (Real.exp_nonneg _) (hf x hx)))
    (Eventually.of_forall (Ioi_subset_Ioi hR))) (Real.exp_nonneg _))
