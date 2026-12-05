-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouExponentialWeightedRightMeshLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:18:03.355847+00:00
-- url     : https://prove2.me/submissions/b7e3095b-7796-488d-afa2-9ca06b5bf6e4

import Theorems.hex_18.hex_b7.Thm_Kyprianou_Ch04_kw47_right_grid_integral_convergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
open scoped BigOperators ENNReal
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : Measurable f)
    (hRight : ∀ s, ContinuousWithinAt f (Ici s) s)
    (B : ℝ) (hb : ∀ s, ‖f s‖ ≤ B) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    let u : ℕ → ℕ → ℝ := fun n k => t * ((k : ℝ) / ((n : ℝ) + 1))
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), 
      (Real.exp (c * u n (k + 1)) - Real.exp (c * u n k)) * f (u n (k + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, c * Real.exp (c * s) * f s)) := by
  dsimp only
  let W : ℝ → ℝ := fun s => c * Real.exp (c*s)
  let μ : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (W s))
  have hW : Continuous W := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hW0 (s : ℝ) : 0 ≤ W s := mul_nonneg hc.le (Real.exp_pos _).le
  have hAnti (a b : ℝ) :
      (∫ s in a..b, W s) = Real.exp (c*b) - Real.exp (c*a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hW.intervalIntegrable (μ := volume) a b)
    intro x _
    simpa [W, id, mul_comm] using (((hasDerivAt_id x).const_mul c).exp)
  have hCell (a b : ℝ) (hab : a ≤ b) :
      μ (Ioc a b) = ENNReal.ofReal (Real.exp (c*b) - Real.exp (c*a)) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hW.intervalIntegrable (μ := volume) a b)
    change volume.withDensity (fun s => ENNReal.ofReal (W s)) (Ioc a b) = _
    rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall hW0), ← intervalIntegral.integral_of_le hab, hAnti]
  have : IsFiniteMeasure (μ.restrict (Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (by rw [hCell 0 t ht]; exact ENNReal.ofReal_ne_top)
  have hCellReal (a b : ℝ) (hab : a ≤ b) :
      (μ (Ioc a b)).toReal = Real.exp (c*b) - Real.exp (c*a) := by
    rw [hCell a b hab, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc.le)))]
  let u : ℕ → ℕ → ℝ := fun n k => t * ((k : ℝ) / ((n : ℝ)+1))
  have hn (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hu (n : ℕ) : Monotone (u n) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (hn n).le) ht
  have huu (n : ℕ) : u n (n + 1) = t := by
    simp [u, div_self (hn n).ne']
  have hStep (n i : ℕ) : u n (i+1) - u n i = t * (1 / ((n : ℝ)+1)) := by
    simp only [u, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have hDelta : Tendsto (fun n : ℕ => t * (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have h := Kyprianou.Ch04.kw47_right_grid_integral_convergence μ 0 t f B hf hb hRight
    u (fun n => n+1) (fun n => hu n) (fun n => by simp [u]) huu
    (fun n => t * (1 / ((n : ℝ)+1))) hDelta (fun n i _ => (hStep n i).le)
  have heq (n : ℕ) : (∑ i ∈ Finset.range (n+1), 
      (μ (Ioc (u n i) (u n (i+1)))).toReal * f (u n (i+1))) =
      ∑ i ∈ Finset.range (n+1),
        (Real.exp (c * u n (i+1)) - Real.exp (c * u n i)) * f (u n (i+1)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hCellReal _ _ (hu n (Nat.le_succ i))]
  have hIntegral : (∫ s in Ioc 0 t, f s ∂μ) = ∫ s in (0 : ℝ)..t, W s * f s := by
    change (∫ s in Ioc 0 t, f s ∂(volume.withDensity fun s => ENNReal.ofReal (W s))) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (hW.measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Ioc,
      intervalIntegral.integral_of_le ht]
    simp only [ENNReal.toReal_ofReal (hW0 _), smul_eq_mul]
  simpa only [heq, hIntegral] using h
