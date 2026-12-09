-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedWeightedAbsoluteContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:02.185475+00:00
-- url     : https://prove2.me/submissions/4e27c45d-3d37-455e-8ae8-77812f785c1e

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Theorems.hex_76.hex_19.Thm_Renaud2019_Parisian_Bridges_weightedDerivativeTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hN : ∀ x ≥ (0 : ℝ), 0 ≤ W x) (hm : Monotone W)
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hAC : ∀ x ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (fun y => W (x+y)) 0 b) :
    ∀ x ≥ 0, IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv W (x+y)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y)) =
      θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))-W x := by
  intro x hx
  let V (y : ℝ) := W (x+y)
  let E (y : ℝ) := Real.exp (-θ*y)
  have hShift (F : ℝ → ℝ)
      (hIF : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*F y) (Ioi 0)) :
      IntegrableOn (fun y : ℝ => E y*F (x+y)) (Ioi 0) := by
    have hMx : MeasurePreserving (fun y : ℝ => y+x) volume volume :=
      ⟨(continuous_id.add continuous_const).measurable,by rw [map_add_right_eq_self]⟩
    have hS : (fun y : ℝ => y+x) ⁻¹' Ioi x = Ioi 0 := by ext y; simp
    have hA := (MeasurePreserving.integrableOn_comp_preimage hMx
      (Homeomorph.addRight x).measurableEmbedding).2 (hIF.mono_set (Ioi_subset_Ioi hx))
    have hB : IntegrableOn (fun y : ℝ => Real.exp (θ*x)*(Real.exp (-θ*(y+x))*F (y+x))) (Ioi 0) := by
      have hh : IntegrableOn (fun y : ℝ => Real.exp (-θ*(y+x))*F (y+x)) (Ioi 0) := by
        simpa only [hS, Function.comp_def] using hA
      exact hh.const_mul _
    convert hB using 1
    ext y
    dsimp [E]
    rw [← mul_assoc, ← Real.exp_add, add_comm x y]
    congr 2
    ring
  have hEV : IntegrableOn (E*V) (Ioi 0) := hShift W hI
  have hEVTop : Tendsto (E*V) atTop (𝓝 0) := by
    have hTail := tendsto_integral_Ioi_zero (f := E*V) (μ := volume) (b := id) tendsto_id
    have hlim : Tendsto (fun b : ℝ => Real.exp θ*(∫ y in Ioi b, (E*V) y)) atTop (𝓝 0) := by
      simpa only [id_eq,mul_zero] using hTail.const_mul (Real.exp θ)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      exact mul_nonneg (Real.exp_pos _).le (hN _ (add_nonneg hx hb))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      have hw : IntegrableOn (E*V) (Ioi b) := hEV.mono_set (Ioi_subset_Ioi hb)
      have hd : (∫ _ in Ioc b (b+1), (E*V) b) = (E*V) b := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc]
        simp [smul_eq_mul]
      have hle : (∫ _ in Ioc b (b+1), (E*V) b) ≤
          ∫ y in Ioc b (b+1), Real.exp θ*(E*V) y := by
        apply setIntegral_mono_on (integrableOn_const (by simp : volume (Ioc b (b+1)) ≠ ⊤))
          ((hw.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc
        intro y hy
        have h1 : -θ*b ≤ θ + -θ*y := by
          nlinarith [mul_nonneg hθ (sub_nonneg.mpr hy.2)]
        have h2 : W (x+b) ≤ W (x+y) :=
          hm (add_le_add_right hy.1.le x)
        change Real.exp (-θ*b)*W (x+b) ≤ Real.exp θ*(Real.exp (-θ*y)*W (x+y))
        rw [← mul_assoc, ← Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr h1) h2 (hN _ (add_nonneg hx hb)) (Real.exp_pos _).le
      rw [hd, integral_const_mul] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hw ?_ (Filter.Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)) (Real.exp_pos _).le)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      exact mul_nonneg (Real.exp_pos _).le (hN _ (add_nonneg hx (hb.trans (show b < y from hy).le)))
  have H := Renaud2019.Parisian.Bridges.weightedDerivativeTail V θ (hAC x hx)
    (fun a b hab => hm (add_le_add_right hab x)) hEV hEVTop
  simpa only [V, deriv_comp_const_add,add_zero] using H
