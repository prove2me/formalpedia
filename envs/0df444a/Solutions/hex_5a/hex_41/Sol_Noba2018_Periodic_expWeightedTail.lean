-- Prove2me | solution 1 for Noba2018.Periodic.expWeightedTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:39.011676+00:00
-- url     : https://prove2.me/submissions/c36a0416-36be-470d-8d4c-71a1b534dfa8

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (θ a : ℝ) (hθ : 0 ≤ θ)
    (hf : ∀ x > a, 0 ≤ f x)
    (hm : MonotoneOn f (Ioi a))
    (hi : IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi a)) :
    Tendsto (fun x => Real.exp (-θ*x)*f x) atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun x => Real.exp (-θ*x)*f x
  suffices hh : Tendsto (fun x => Real.exp (-θ*(x+1))*f x) atTop (𝓝 0) by
    have H := hh.const_mul (Real.exp θ)
    simp only [mul_zero] at H
    exact H.congr fun x => by
      change Real.exp θ * (Real.exp (-θ*(x+1))*f x) = G x
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have hnonneg : ∀ᶠ x in atTop, 0 ≤ Real.exp (-θ*(x+1))*f x := by
    filter_upwards [eventually_gt_atTop a] with x hx
    exact mul_nonneg (Real.exp_pos _).le (hf x hx)
  have hbound : ∀ᶠ x in atTop,
      Real.exp (-θ*(x+1))*f x ≤ ∫ y in Ioi x, G y := by
    filter_upwards [eventually_gt_atTop a] with x hx
    have hsub : Ioc x (x+1) ⊆ Ioi x := fun _ hy => hy.1
    have hit : IntegrableOn G (Ioi x) := hi.mono_set (Ioi_subset_Ioi hx.le)
    have hic : IntegrableOn (fun _ : ℝ => Real.exp (-θ*(x+1))*f x) (Ioc x (x+1)) :=
      integrableOn_const (by simp)
    have hconst : (∫ y in Ioc x (x+1), Real.exp (-θ*(x+1))*f x) =
        Real.exp (-θ*(x+1))*f x := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : x ≤ x+1),
        show x+1-x = 1 by ring, one_smul]
    rw [← hconst]
    refine (setIntegral_mono_on hic (hit.mono_set hsub) measurableSet_Ioc ?_).trans ?_
    · intro y hy
      have hyx : x ≤ y := hy.1.le
      have hay : a < y := hx.trans_le hyx
      have hexp : Real.exp (-θ*(x+1)) ≤ Real.exp (-θ*y) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left hy.2 (neg_nonpos.mpr hθ)
      exact mul_le_mul hexp (hm hx hay hyx) (hf x hx) (Real.exp_pos _).le
    · refine setIntegral_mono_set hit ?_ (Filter.Eventually.of_forall fun _ hy => hsub hy)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (Real.exp_pos _).le (hf y (hx.trans hy))
  exact squeeze_zero' hnonneg hbound
    (tendsto_integral_Ioi_zero tendsto_id)

#print axioms solution
