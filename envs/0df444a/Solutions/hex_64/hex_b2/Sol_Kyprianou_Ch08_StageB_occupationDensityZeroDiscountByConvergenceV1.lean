-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.occupationDensityZeroDiscountByConvergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:17.196914+00:00
-- url     : https://prove2.me/submissions/7a53e3af-01c2-4b88-b6f3-72656610cd57

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Basic

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (ν : Measure ℝ≥0) (f : ℝ≥0 → ℝ≥0∞)
    (hf : AEMeasurable f ν) (G : ℕ → E → ℝ≥0∞) (g : E → ℝ≥0∞)
    (hG : ∀ n, AEMeasurable (G n) μ) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hBd : ∀ n, G n ≤ᵐ[μ] fun _ => M)
    (hLim : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (g z)))
    (hEq : ∀ n : ℕ, (∫⁻ t, ENNReal.ofReal
        (Real.exp (-(1 / ((n : ℝ) + 1)) * (t : ℝ))) * f t ∂ν) =
      ∫⁻ z, G n z ∂μ) :
    (∫⁻ t, f t ∂ν) = ∫⁻ z, g z ∂μ := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let w : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t => ENNReal.ofReal (Real.exp (-d n * (t : ℝ)))
  let F : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t => w n t * f t
  have hWM (t : ℝ≥0) : Monotone (fun n => w n t) := by
    intro i j hij
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hd : d j ≤ d i := one_div_le_one_div_of_le (by positivity) (add_le_add_left hcast 1)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hd) t.coe_nonneg))
  have hFM : Monotone F := fun _ _ hij t => mul_le_mul_left (hWM t hij) _
  have hFa : ∀ n, AEMeasurable (F n) ν := by
    intro n
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable)).ennreal_ofReal.aemeasurable.mul hf
  have hW (t : ℝ≥0) : (⨆ n, w n t) = 1 := by
    have h0 : Tendsto d atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun n => -d n * (t : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero, zero_mul] using
        (h0.neg.mul (tendsto_const_nhds (x := (t : ℝ))))
    have he : Tendsto (fun n => Real.exp (-d n * (t : ℝ))) atTop (𝓝 1) := by
      change Tendsto (Real.exp ∘ (fun n => -d n * (t : ℝ))) atTop (𝓝 1)
      rw [← Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp hx
    have hOne : Tendsto (fun n => w n t) atTop (𝓝 1) := by
      change Tendsto (ENNReal.ofReal ∘ (fun n => Real.exp (-d n * (t : ℝ)))) atTop (𝓝 1)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hWM t)) hOne
  have hSup : (⨆ n, ∫⁻ t, F n t ∂ν) = ∫⁻ t, f t ∂ν := by
    rw [← lintegral_iSup' hFa (Eventually.of_forall fun t i j hij => hFM hij t)]
    apply lintegral_congr
    intro t
    simp only [F, ← ENNReal.iSup_mul, hW, one_mul]
  have hLM : Monotone (fun n => ∫⁻ t, F n t ∂ν) :=
    fun _ _ hij => lintegral_mono (hFM hij)
  have hLH := tendsto_atTop_iSup hLM
  rw [hSup] at hLH
  have hFin : (∫⁻ _ : E, M ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hM (measure_ne_top μ _)
  have hRH := tendsto_lintegral_of_dominated_convergence' (fun _ => M) hG hBd hFin hLim
  have hFun : (fun n => ∫⁻ t, F n t ∂ν) = fun n => ∫⁻ z, G n z ∂μ := funext hEq
  rw [hFun] at hLH
  exact tendsto_nhds_unique hLH hRH
