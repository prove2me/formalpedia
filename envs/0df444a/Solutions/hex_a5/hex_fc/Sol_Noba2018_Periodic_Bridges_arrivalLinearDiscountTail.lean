-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalLinearDiscountTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:47.167433+00:00
-- url     : https://prove2.me/submissions/b0035e2b-8ec8-4c96-b7ea-9b9b159ed5d9

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*max 0 (y-b)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*max 0 (y-b)) = Real.exp (-θ*b)/θ^2 := by
  let f (z : ℝ) := z*Real.exp (-(θ*z))
  let m (z : ℝ) := z+b
  let ϕ (y : ℝ) := Real.exp (-θ*y)*(y-b)
  have ht : 0 < θ/2 := by linarith
  have hI : IntegrableOn f (Ioi 0) := by
    have hg := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).const_mul (2/θ)
    apply hg.mono' (by fun_prop : Continuous f).aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun z hz => ?_)
    have hz' : 0 ≤ z := le_of_lt (show 0 < z from hz)
    change ‖f z‖ ≤ (2/θ)*Real.exp (-(θ/2)*z)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hz' (Real.exp_nonneg _))]
    have h := (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans (Real.add_one_le_exp ((θ/2)*z))
    calc
      _ = ((2/θ)*Real.exp (-(θ*z)))*((θ/2)*z) := by
        field_simp [hθ.ne']
      _ ≤ ((2/θ)*Real.exp (-(θ*z)))*Real.exp ((θ/2)*z) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (Real.exp_nonneg _))
      _ = _ := by
        rw [mul_assoc,← Real.exp_add,show -(θ*z)+(θ/2)*z = -(θ/2)*z by ring]
  have hExact : (∫ z in Ioi (0:ℝ), f z) = 1/θ^2 := by
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hθ
    have h₂ : Real.Gamma 2 = 1 := by
      convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
    norm_num [h₂] at hG
    simpa only [f,Real.rpow_one,one_div] using hG
  have hEmb : MeasurableEmbedding m :=
    (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
  have hPres : MeasurePreserving m volume volume := measurePreserving_add_right volume b
  have hZ : m ⁻¹' Ioi b = Ioi 0 := by ext z; simp [m]
  have hEq (z : ℝ) : ϕ (m z) = Real.exp (-θ*b)*f z := by
    change Real.exp (-θ*(z+b))*(z+b-b) = Real.exp (-θ*b)*(z*Real.exp (-(θ*z)))
    rw [show -θ*(z+b) = -θ*b + -(θ*z) by ring,Real.exp_add,add_sub_cancel_right]
    ring
  have hT : IntegrableOn ϕ (Ioi b) := by
    apply (hPres.integrableOn_comp_preimage hEmb).1
    rw [hZ]
    have hI' : IntegrableOn (fun z => Real.exp (-θ*b)*f z) (Ioi 0) :=
      hI.const_mul (Real.exp (-θ*b))
    refine hI'.congr_fun ?_ measurableSet_Ioi
    intro z _
    exact (hEq z).symm
  have hC : (Ioi (0:ℝ)).indicator (fun y => Real.exp (-θ*y)*max 0 (y-b)) =
      (Ioi b).indicator ϕ := by
    funext y
    by_cases h : b < y
    · simp [ϕ,Set.indicator_of_mem, h,hb.trans_lt h,max_eq_right (sub_nonneg.mpr h.le)]
    · by_cases j : 0 < y
      · simp [h,j,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
      · simp [h,j]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi,hC,integrable_indicator_iff measurableSet_Ioi]
    exact hT
  · rw [← integral_indicator measurableSet_Ioi,hC,integral_indicator measurableSet_Ioi]
    calc
      _ = ∫ z in Ioi (0:ℝ), ϕ (m z) := by
        rw [← hZ,← hEmb.setIntegral_map,hPres.map_eq]
      _ = Real.exp (-θ*b)/θ^2 := by
        simp_rw [hEq,integral_const_mul,hExact]
        ring
