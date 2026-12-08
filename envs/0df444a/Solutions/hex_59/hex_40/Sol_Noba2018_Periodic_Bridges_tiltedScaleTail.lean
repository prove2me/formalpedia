-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.tiltedScaleTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:10:11.560671+00:00
-- url     : https://prove2.me/submissions/65cbbcef-a9d7-4dd0-a9ef-4410dcddc614

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (r θ : ℝ) (hr : 0 < r)
    (hneg : ∀ y < 0, W y = 0)
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hL : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = r⁻¹) :
    ∀ x : ℝ,
      (if x < 0 then Real.exp (θ*x) else
        Real.exp (θ*x) - r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y)) =
        r*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)) := by
  let f (y : ℝ) := Real.exp (-θ*y)*W y
  have hfge : ∀ᵐ (y:ℝ) ∂volume, y ≠ 0 := ae_iff.mpr (by simp)
  have he : (Ioi (0:ℝ)).indicator f =ᵐ[volume] f := by
    filter_upwards [hfge] with y hy
    by_cases h : 0 < y
    · simp [Set.indicator_of_mem, h]
    · have h' : y < 0 := lt_of_le_of_ne (le_of_not_gt h) hy
      simp [f,h,hneg y h']
  have hf : Integrable f volume := hI.integrable_indicator measurableSet_Ioi |>.congr he
  intro x
  have hshape : (∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y) =
      Real.exp (θ*x) * (∫ y in (0:ℝ)..x, f y) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    have H : θ*(x-y) = θ*x + -θ*y := by ring
    simp [f,H,Real.exp_add,mul_assoc]
  have htail : (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (x+y)) =
      Real.exp (θ*x) * ∫ z in Ioi x, f z := by
    have A : MeasurableEmbedding (fun y : ℝ => y+x) :=
      (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
    have hMap : (fun y : ℝ => y+x) ⁻¹' Ioi x = Ioi 0 := by
      ext y
      simp
    have t : (∫ y in Ioi (0:ℝ), f (y+x)) = ∫ z in Ioi x, f z := by
      rw [← hMap,← A.setIntegral_map,map_add_right_eq_self]
    rw [← t,← integral_const_mul]
    congr 1
    funext y
    simp only [f,← mul_assoc,← Real.exp_add,add_comm y x]
    ring_nf
  have hF : (∫ y in (0:ℝ)..x, f y) + (∫ y in Ioi x, f y) = r⁻¹ := by
    rw [intervalIntegral.integral_interval_add_Ioi hf.integrableOn hf.integrableOn]
    exact hL
  have H := congrArg (fun z : ℝ => r*z) hF
  rw [mul_inv_cancel₀ hr.ne'] at H
  have H' : r*(∫ y in Ioi x, f y) = 1-r*(∫ y in (0:ℝ)..x, f y) := by linarith
  have hSwap : r*(Real.exp (θ*x) * ∫ z in Ioi x, f z) =
      Real.exp (θ*x) * (r*∫ z in Ioi x, f z) := mul_left_comm _ _ _
  rw [hshape,htail,hSwap,H']
  by_cases hx : x < 0
  · rw [if_pos hx]
    have hZero : (∫ y in (0:ℝ)..x, f y) = 0 := by
      rw [intervalIntegral.integral_of_ge hx.le]
      have hA : (∫ y in Ioc x 0, f y) = ∫ y in Ioc x 0, (0:ℝ) := by
        apply setIntegral_congr_ae measurableSet_Ioc
        filter_upwards [hfge] with y hy hy'
        simp [f,hneg y (lt_of_le_of_ne hy'.2 hy)]
      simp [hA]
    simp [hZero]
  · rw [if_neg hx]
    ring
