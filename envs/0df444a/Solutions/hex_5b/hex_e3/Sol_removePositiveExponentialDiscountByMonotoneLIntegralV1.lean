-- Prove2me | solution 1 for removePositiveExponentialDiscountByMonotoneLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:32:29.56319+00:00
-- url     : https://prove2.me/submissions/9d43f04b-e668-49dd-b29a-307967b68a5c

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (M : Measure E) (f : E → ENNReal)
    (hf : Measurable f) (T : E → ℝ) (hT : Measurable T) (hT₀ : ∀ z, 0 ≤ T z)
    (q : Nat → ℝ) (hq : ∀ n, 0 ≤ q n) (hMono : Antitone q)
    (hZero : Tendsto q atTop (𝓝 0)) :
    (⨆ n, ∫⁻ z, ENNReal.ofReal (Real.exp (-q n * T z)) * f z ∂M) =
      ∫⁻ z, f z ∂M := by
  let w (n : Nat) (z : E) := ENNReal.ofReal (Real.exp (-q n * T z))
  have hm (n : Nat) : Measurable (w n * f) := by
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hT.const_mul _))).mul hf
  have hmonow (z : E) : Monotone (fun n => w n z) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hMono hij)) (hT₀ z)
  have hmF : Monotone (fun n => w n * f) := by
    intro i j hij z
    change w i z * f z ≤ w j z * f z
    gcongr
    exact hmonow z hij
  have hSup (z : E) : (⨆ n, w n z) = 1 := by
    apply le_antisymm
    · apply iSup_le
      intro n
      have hx : -q n * T z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq n)) (hT₀ z)
      change ENNReal.ofReal (Real.exp (-q n * T z)) ≤ 1
      rw [← ENNReal.ofReal_one,← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
    · have hn : Tendsto (fun n => -q n * T z) atTop (𝓝 0) := by
        simpa using (hZero.neg.mul_const (T z))
      have hL : Tendsto (fun n => w n z) atTop (𝓝 1) := by
        simpa only [w,Function.comp_def,Real.exp_zero,ENNReal.ofReal_one] using ((ENNReal.continuous_ofReal.tendsto (Real.exp 0)).comp
          ((Real.continuous_exp.tendsto 0).comp hn))
      exact le_of_tendsto hL (Eventually.of_forall (fun n => le_iSup (fun n => w n z) n))
  change (⨆ n, ∫⁻ z, (w n * f) z ∂M) = _
  rw [← lintegral_iSup hm hmF]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,← ENNReal.iSup_mul,hSup,one_mul]
