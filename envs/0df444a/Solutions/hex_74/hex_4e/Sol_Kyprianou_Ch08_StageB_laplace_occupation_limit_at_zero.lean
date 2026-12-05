-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.laplace_occupation_limit_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:57.702492+00:00
-- url     : https://prove2.me/submissions/522d8485-cb16-4b33-942a-5fb9bc943ef1

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (hg : AEMeasurable g μ)
    (q : ℕ → ℝ) (hQ : Antitone q) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q n*(t:ℝ))) * g t ∂μ)
      atTop (𝓝 (∫⁻ t, g t ∂μ)) := by
  let F (n : ℕ) (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q n*(t:ℝ))) * g t
  have hFm (n : ℕ) : AEMeasurable (F n) μ :=
    ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).measurable.aemeasurable).mul hg
  have hM (t : ℝ≥0) : Monotone (fun n => F n t) := by
    intro i j hij
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hQ hij)) t.coe_nonneg
  have hT (t : ℝ≥0) : Tendsto (fun n => F n t) atTop (𝓝 (g t)) := by
    have hReal : Tendsto (fun n => -q n*(t:ℝ)) atTop (𝓝 (0:ℝ)) := by
      simpa only [neg_zero,zero_mul] using hq.neg.mul_const (t:ℝ)
    have h : Tendsto (fun n => ENNReal.ofReal (Real.exp (-q n*(t:ℝ)))) atTop (𝓝 1) := by
      have hh := ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt
          (x := (0 : ℝ))).tendsto.comp hReal
      change Tendsto (fun n => ENNReal.ofReal (Real.exp (-q n*(t:ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp 0))) at hh
      simpa only [Real.exp_zero,ENNReal.ofReal_one] using hh
    simpa only [one_mul,F] using
      ENNReal.Tendsto.mul_const (b := g t) h (Or.inl one_ne_zero)
  have hSup (t : ℝ≥0) : (⨆ n, F n t) = g t :=
    tendsto_nhds_unique (tendsto_atTop_iSup (hM t)) (hT t)
  have hEq : (⨆ n, ∫⁻ t, F n t ∂μ) = ∫⁻ t, g t ∂μ := by
    rw [← lintegral_iSup' hFm (Eventually.of_forall hM)]
    exact lintegral_congr hSup
  have hMon : Monotone (fun n => ∫⁻ t, F n t ∂μ) :=
    fun i j h => lintegral_mono fun t => hM t h
  exact hEq ▸ tendsto_atTop_iSup hMon
