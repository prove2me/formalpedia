-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectedDensityZeroDiscountBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:15.862967+00:00
-- url     : https://prove2.me/submissions/1b7382a6-c7eb-4e6e-b55b-7ce9ec1f9b6b

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_f8.hex_8a.Thm_Kyprianou_Ch08_StageB_source_result8_5_v2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical
set_option autoImplicit false

private theorem scaleDiscountAnalyticLimit (V : ℝ → ℝ) (F : ℂ → ℂ)
    (hF : Continuous F) (hVF : ∀ q : ℝ, 0 ≤ q → F (q : ℂ) = (V q : ℂ)) :
    Tendsto (fun n : ℕ => V (1 / ((n : ℝ) + 1))) atTop (𝓝 (V 0)) := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hD : Tendsto d atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR : Tendsto (fun n => ((d n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hD
  have hT : Tendsto (fun n => (F (d n : ℂ)).re) atTop (𝓝 ((F ((0 : ℝ) : ℂ)).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hF.continuousAt.tendsto.comp hR)
  have hEq : (fun n => (F (d n : ℂ)).re) = (fun n => V (d n)) := by
    funext n
    rw [hVF _ (by dsimp [d]; positivity)]
    rfl
  rw [hEq, hVF 0 le_rfl] at hT
  exact hT

private theorem scaleDiscountMeas {ψ W : ℝ → ℝ} {q : ℝ} (hW : IsQScale ψ q W) :
    Measurable W := by
  have hEq : (Ici 0).piecewise W (fun _ => 0) = W := by
    funext z
    by_cases hz : 0 ≤ z
    · simp [Set.piecewise, hz]
    · simp [Set.piecewise, hz, hW.2.1 z (lt_of_not_ge hz)]
  rw [← hEq]
  exact hW.2.2.2.1.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici

theorem solution (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let G : ℕ → ℝ → ℝ≥0∞ := fun n y => ENNReal.ofReal
      (W (d n) (a-y) * Zscale (d n) (W (d n)) x / Zscale (d n) (W (d n)) a -
        W (d n) (x-y))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, Measurable (G n)) ∧
      (∀ n y, y ∈ Ico 0 a → G n y ≤ ENNReal.ofReal M) ∧
      ∀ y : ℝ, Tendsto (fun n => G n y) atTop
        (𝓝 (ENNReal.ofReal (W 0 (a-y) - W 0 (x-y)))) := by
  classical
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have hWlim (z : ℝ) : Tendsto (fun n => W (d n) z) atTop (𝓝 (W 0 z)) := by
    by_cases hz : 0 ≤ z
    · obtain ⟨F, hF, hFW⟩ := source_result8_3_v2 ψ W hW z hz
      exact scaleDiscountAnalyticLimit (fun q => W q z) F hF.continuous hFW
    · simp_rw [fun n => (hW _ (hd n)).2.1 z (lt_of_not_ge hz),
        (hW 0 le_rfl).2.1 z (lt_of_not_ge hz)]
      exact tendsto_const_nhds
  have hZlim (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun n => Zscale (d n) (W (d n)) z) atTop (𝓝 (1 : ℝ)) := by
    rcases eq_or_lt_of_le hz with rfl | hp
    · simpa [Zscale] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · obtain ⟨F, hF, hFW⟩ := source_result8_5_v2 ψ W hW z hp
      simpa only [Zscale, zero_mul, add_zero] using
        (scaleDiscountAnalyticLimit (fun q => Zscale q (W q) z) F hF.continuous hFW)
  let r : ℕ → ℝ := fun n => Zscale (d n) (W (d n)) x / Zscale (d n) (W (d n)) a
  have hR : Tendsto r atTop (𝓝 1) := by
    have hdv := (hZlim x hx).div (hZlim a ha.le) (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_self (one_ne_zero : (1 : ℝ) ≠ 0)] at hdv
    exact hdv
  have hZ (n : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ Zscale (d n) (W (d n)) z := by
    unfold Zscale
    exact add_nonneg zero_le_one (mul_nonneg (hd n)
      (intervalIntegral.integral_nonneg_of_forall hz (hW _ (hd n)).2.2.1))
  have hr (n : ℕ) : 0 ≤ r n := div_nonneg (hZ n x hx) (hZ n a ha.le)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hWlim a)).bddAbove
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hR).bddAbove
  have hB0 : 0 ≤ B := ((hW _ (hd 0)).2.2.1 a).trans (hB ⟨0, rfl⟩)
  have hC0 : 0 ≤ C := (hr 0).trans (hC ⟨0, rfl⟩)
  let g (n : ℕ) (y : ℝ) := W (d n) (a-y) * r n - W (d n) (x-y)
  change ∃ M : ℝ, 0 ≤ M ∧ (∀ n, Measurable (fun y => ENNReal.ofReal (W (d n) (a-y) *
    Zscale (d n) (W (d n)) x / Zscale (d n) (W (d n)) a - W (d n) (x-y)))) ∧
    (∀ n y, y ∈ Ico 0 a → ENNReal.ofReal (W (d n) (a-y) * Zscale (d n) (W (d n)) x /
      Zscale (d n) (W (d n)) a - W (d n) (x-y)) ≤ ENNReal.ofReal M) ∧
    ∀ y, Tendsto (fun n => ENNReal.ofReal (W (d n) (a-y) * Zscale (d n) (W (d n)) x /
      Zscale (d n) (W (d n)) a - W (d n) (x-y))) atTop
      (𝓝 (ENNReal.ofReal (W 0 (a-y) - W 0 (x-y))))
  simp_rw [mul_div_assoc]
  refine ⟨B*C, mul_nonneg hB0 hC0, ?_, ?_, ?_⟩
  · intro n
    have hM := scaleDiscountMeas (hW _ (hd n))
    exact ((((hM.comp (measurable_const.sub measurable_id)).mul_const (r n))).sub
      (hM.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  · intro n y hy
    have hWt : W (d n) (a-y) ≤ W (d n) a :=
      (hW _ (hd n)).2.2.2.2.1 (sub_nonneg.mpr hy.2.le) ha.le (sub_le_self _ hy.1)
    exact ENNReal.ofReal_le_ofReal
      ((sub_le_self _ ((hW _ (hd n)).2.2.1 _)).trans
        (mul_le_mul (hWt.trans (hB ⟨n,rfl⟩)) (hC ⟨n,rfl⟩) (hr n) hB0))
  · intro y
    have hh : Tendsto (fun n => g n y) atTop (𝓝 (W 0 (a-y) - W 0 (x-y))) := by
      simpa only [g, mul_one] using ((hWlim (a-y)).mul hR).sub (hWlim (x-y))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
