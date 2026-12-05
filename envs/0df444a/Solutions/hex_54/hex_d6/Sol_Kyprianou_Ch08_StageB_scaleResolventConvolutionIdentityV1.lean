-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.scaleResolventConvolutionIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:15.597745+00:00
-- url     : https://prove2.me/submissions/99b4218c-4703-4ab2-913e-3976ed98fa63

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem localContinuousCausalConvolutionV1
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x : ℝ => ∫ t in Ioc (0 : ℝ) x, f t * g (x-t)) (Ioi 0) := by
  let F := fun x : ℝ => f (max x 0)
  let G := fun x : ℝ => g (max x 0)
  have hF : Continuous F := by
    apply continuousOn_univ.mp
    exact hf.comp ((continuous_id.max continuous_const).continuousOn) (fun x _ => le_max_right x 0)
  have hG : Continuous G := by
    apply continuousOn_univ.mp
    exact hg.comp ((continuous_id.max continuous_const).continuousOn) (fun x _ => le_max_right x 0)
  let H := fun x t : ℝ => F (x*t) * G (x-x*t)
  have hH : Continuous (Function.uncurry H) := by
    dsimp [H, Function.uncurry]
    fun_prop
  have hInt := continuous_parametric_integral_of_continuous (μ := volume) hH
    (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))
  have hAll : Continuous (fun x : ℝ => x * ∫ t in Icc (0 : ℝ) 1, H x t) :=
    continuous_id.mul hInt
  apply hAll.continuousOn.congr
  intro x hx
  have hx' : 0 < x := hx
  dsimp only
  have hcalc : (∫ t in Ioc (0 : ℝ) x, f t * g (x-t)) =
      x * ∫ t in Ioc (0 : ℝ) 1, f (x*t) * g (x-x*t) := by
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun t => f t * g (x-t)) x
    simpa only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hx'.le] using hs.symm
  rw [hcalc, restrict_Ioc_eq_restrict_Icc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hxt : 0 ≤ x*t := mul_nonneg hx'.le ht.1
  have hxt' : 0 ≤ x-x*t := sub_nonneg.mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hx'.le)
  simp only [H, F, G, max_eq_left hxt, max_eq_left hxt']

theorem solution
    (ψ U V : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hU : IsQScale ψ 0 U) (hV : IsQScale ψ q V)
    (hDom : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p)
    (y : ℝ) (hy : 0 < y) :
    V y = U y + q * ∫ x in Ioc (0 : ℝ) y, U x * V (y-x) := by
  let C := fun y : ℝ => ∫ x in Ioc (0 : ℝ) y, U x * V (y-x)
  have hUC : ContinuousOn U (Ici 0) := hU.2.2.2.1
  have hVC : ContinuousOn V (Ici 0) := hV.2.2.2.1
  have hCC : ContinuousOn C (Ioi 0) := localContinuousCausalConvolutionV1 U V hUC hVC
  have hCnon (x : ℝ) : 0 ≤ C x := integral_nonneg (fun z =>
    mul_nonneg (hU.2.2.1 z) (hV.2.2.1 (x-z)))
  apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq V (fun x => U x + q*C x)
    (max (Phi ψ 0) (Phi ψ q)) (hVC.mono Ioi_subset_Ici_self)
    ((hUC.mono Ioi_subset_Ici_self).add (continuousOn_const.mul hCC))
    (fun x _ => hV.2.2.1 x) (fun x _ => add_nonneg (hU.2.2.1 x) (mul_nonneg hq.le (hCnon x))) ?_ y hy
  intro t ht
  have h0lt : Phi ψ 0 < t := (le_max_left _ _).trans_lt ht
  have hqlt : Phi ψ q < t := (le_max_right _ _).trans_lt ht
  have ht0 : 0 ≤ t := hU.1.2.1.1.trans h0lt.le
  have hUt := hU.2.2.2.2.2 t ht0 h0lt
  have hVt := hV.2.2.2.2.2 t ht0 hqlt
  have hJ := AvramDividend.Classical.positive_causal_convolution_laplace_integrable U V t
    (by simpa only [neg_mul] using hUt.1) (by simpa only [neg_mul] using hVt.1)
  have hCJ : IntegrableOn (fun x => Real.exp (-t*x) * C x) (Ioi 0) := by
    simpa only [C, neg_mul] using hJ
  have hI2 : (fun x => Real.exp (-t*x) * (U x + q*C x)) =
      fun x => Real.exp (-t*x) * U x + q * (Real.exp (-t*x) * C x) := by
    funext x; ring
  rw [hI2]
  refine ⟨hVt.1, hUt.1.add (hCJ.const_mul q), ?_⟩
  rw [hVt.2, integral_add hUt.1 (hCJ.const_mul q), integral_const_mul, hUt.2]
  have hP := AvramDividend.Classical.positive_causal_convolution_laplace_product U V t
    (by simpa only [neg_mul] using hUt.1) (by simpa only [neg_mul] using hVt.1)
  have heq : (∫ x in Ioi (0 : ℝ), Real.exp (-t*x)*C x) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-t*x)*U x) *
      (∫ x in Ioi (0 : ℝ), Real.exp (-t*x)*V x) := by
    simpa only [C, neg_mul] using hP
  rw [heq, hUt.2, hVt.2, sub_zero]
  have hden0 := (hDom 0 le_rfl).2 t ht0 |>.mp h0lt
  have hdenq := (hDom q hq.le).2 t ht0 |>.mp hqlt
  field_simp [hden0.ne', (sub_pos.mpr hdenq).ne']
  <;> ring
