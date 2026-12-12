-- Prove2me | solution 1 for ExPostPrivacy.laplace_difference_tail
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:14:08.832805+00:00
-- url     : https://prove2.me/submissions/d5bfa2c2-8302-4fcd-9dcb-f9797bc47d33

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal
private theorem lap_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-|x| / t) / (2*t)) := by
  apply Integrable.div_const
  have h : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic (inv_pos.mpr ht) 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv,mul_comm]
  have k : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht)) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv,neg_mul,neg_mul,mul_comm]
  simpa using h.union k

private theorem lap_integral (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x| / t) / (2*t))) = 1 := by
  let f := fun x : ℝ => Real.exp (-|x| / t) / (2*t)
  have hl : (∫ x in Set.Iic (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (t⁻¹*x)/(2*t)) (Set.Iic 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv x,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Iic he,integral_div,
      integral_exp_mul_Iic (inv_pos.mpr ht)]
    simp only [mul_zero,Real.exp_zero,one_div,inv_inv]
    field_simp
  have hu : (∫ x in Set.Ioi (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (-t⁻¹*x)/(2*t)) (Set.Ioi 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv (-x),neg_mul,neg_mul,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div,inv_inv]
    field_simp
  have he : (∫ x, f x) = 1 := by
    rw [← integral_add_compl measurableSet_Iic (lap_integrable t ht),Set.compl_Iic,hl,hu]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (lap_integrable t ht)
    (ae_of_all _ (fun x => by positivity)), he,ENNReal.ofReal_one]

private theorem upper_tail (c : ℝ) :
    PrivLearn.Generic.laplace 1 (Set.Ioi c) ≤ ENNReal.ofReal (Real.exp (-c)/2) := by
  rw [PrivLearn.Generic.laplace,withDensity_apply _ measurableSet_Ioi]
  calc
    _ ≤ ∫⁻ x : ℝ in Set.Ioi c, ENNReal.ofReal (Real.exp (-x)/2) := by
      refine lintegral_mono (fun x => ?_)
      simp only [div_one,mul_one]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self x))) (by norm_num))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi c).div_const 2)
        (ae_of_all _ (fun x => by positivity)), integral_div,integral_exp_neg_Ioi]

theorem solution (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1) :
    ((PrivLearn.Generic.laplace s).prod (PrivLearn.Generic.laplace 1))
      {z | 2*s*Real.log (1/r) < 2*s*z.2-z.1} ≤ ENNReal.ofReal r := by
  -- The exponential envelope works even for negative thresholds.
  clear hr'
  have hs2 : 0 < 2*s := by positivity
  have hi : SigmaFinite (PrivLearn.Generic.laplace 1) := by
    unfold PrivLearn.Generic.laplace
    infer_instance
  let E := {z : ℝ × ℝ | 2*s*Real.log (1/r) < 2*s*z.2-z.1}
  have hm : MeasurableSet E :=
    measurableSet_lt measurable_const (by fun_prop)
  have he (x : ℝ) : Prod.mk x ⁻¹' E ⊆ Set.Ioi (Real.log (1/r) - |x|/(2*s)) := by
    intro y hy
    change 2*s*Real.log (1/r) < 2*s*y - x at hy
    rw [Set.mem_Ioi,sub_lt_comm, lt_div_iff₀ hs2]
    nlinarith [neg_le_abs x]
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (-(Real.log (1/r) - |x|/(2*s))) / 2)
  have hf : Measurable f := by unfold f;fun_prop
  rw [Measure.prod_apply hm]
  refine le_trans (b := ∫⁻ x, f x ∂PrivLearn.Generic.laplace s)
    (lintegral_mono (fun x => (measure_mono (he x)).trans (upper_tail _))) ?_
  rw [PrivLearn.Generic.laplace,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  let g := fun x : ℝ => ENNReal.ofReal (Real.exp (-|x| / (2*s)) / (2*(2*s)))
  have hg : Measurable g := by unfold g;fun_prop
  have ha (x : ℝ) : ENNReal.ofReal (Real.exp (-|x| / s) / (2*s)) * f x =
      ENNReal.ofReal r * g x := by
    unfold f g
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hr.le,
      div_mul_div_comm,← Real.exp_add,
      show -|x| / s + -(Real.log (1/r) - |x|/(2*s)) = Real.log r + -|x|/(2*s) by
        rw [one_div,Real.log_inv];ring,Real.exp_add,Real.exp_log hr]
    congr 1
    ring
  have heq : (∫⁻ x, g x) = 1 := lap_integral _ hs2
  simp only [Pi.mul_apply,ha]
  rw [lintegral_const_mul _ hg,heq,mul_one]
