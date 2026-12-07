-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.time_conditioned_occupation_of_history_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:18:32.103454+00:00
-- url     : https://prove2.me/submissions/83257a68-f1cf-4821-8e50-260889d24ebe

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 (positiveTimeLebesgue)

private theorem positiveTimeLebesgue_ae_positive :
    ∀ᵐ (t : ℝ≥0) ∂positiveTimeLebesgue, 0 < t := by
  rw [ae_iff]
  have hp : {t : ℝ≥0 | ¬ 0 < t} = {0} := by
    ext t
    simp [not_lt]
  rw [hp, positiveTimeLebesgue, Measure.map_apply continuous_real_toNNReal.measurable (measurableSet_singleton (0 : ℝ≥0)),
    Measure.restrict_apply (continuous_real_toNNReal.measurable (measurableSet_singleton (0 : ℝ≥0)))]
  have hz : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) ∩ Ici (0 : ℝ) = {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Real.toNNReal_eq_zero, mem_Ici]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
  rw [hz, measure_singleton]

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [SFinite Q]
    (X : ℝ≥0 → Ω → ℝ) (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (D : ℝ≥0 → Set Ω) (hD : ∀ t, MeasurableSet (D t))
    (x : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hQ : ∀ (t : ℝ≥0), 0 < t →
      (∫⁻ w, (B.indicator (fun _ : ℝ => (1 : ℝ≥0∞))) (X t w) ∂Q) =
      ∫⁻ w, (D t).indicator (fun u => ENNReal.ofReal (X t u / x)) w *
        B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (X t w) ∂P) :
    (∫⁻ t in Ici (0 : ℝ), Q {w | X (Real.toNNReal t) w ∈ B}) =
      ∫⁻ t : ℝ≥0, ∫⁻ w in D t,
        B.indicator (fun y => ENNReal.ofReal (y / x)) (X t w) ∂P ∂positiveTimeLebesgue := by
  classical
  have hqt : Measurable (fun t : ℝ≥0 => Q {w | X t w ∈ B}) :=
    measurable_measure_prodMk_left (hJ hB)
  rw [← lintegral_map hqt continuous_real_toNNReal.measurable]
  change (∫⁻ t : ℝ≥0, Q {w | X t w ∈ B} ∂positiveTimeLebesgue) = _
  apply lintegral_congr_ae
  filter_upwards [positiveTimeLebesgue_ae_positive] with t ht
  have hv : Measurable (X t) := hJ.comp (measurable_const.prodMk measurable_id)
  have htest : (∫⁻ w, B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (X t w) ∂Q) =
      Q {w | X t w ∈ B} := by
    rw [show (fun w => B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (X t w)) =
        (X t ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) by
          funext w
          by_cases hw : X t w ∈ B <;> simp [hw]]
    change (∫⁻ w, (X t ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) w ∂Q) = _
    exact lintegral_indicator_one (hv hB)
  rw [← htest, hQ t ht, ← lintegral_indicator (hD t)]
  apply lintegral_congr
  intro w
  by_cases hd : w ∈ D t <;> by_cases hb : X t w ∈ B <;> simp [hd,hb]
