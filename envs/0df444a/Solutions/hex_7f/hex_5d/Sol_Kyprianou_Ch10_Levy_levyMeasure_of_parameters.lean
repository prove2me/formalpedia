-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.levyMeasure_of_parameters
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T01:27:46.507584+00:00
-- url     : https://prove2.me/submissions/2ed1bb5c-94ea-4bd7-a91a-3f83ceb6d082

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters) :
    ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)) ∧
      (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0 := by
  have hmeas : Measurable ((↑) : ℝ≥0 → ℝ) := by measurability
  have hpre0 : ((↑) : ℝ≥0 → ℝ) ⁻¹' {0} = {0} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact NNReal.coe_eq_zero
  have hpreIio : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Iio 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact not_lt_of_ge z.2 hz
  have h0 : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) {0} = 0 := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 0), hpre0]
    exact T.no_zero_atom
  have hIio : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio, hpreIio]
    simp
  have hmeas_int : Measurable (fun x : ℝ => ENNReal.ofReal (min 1 (x ^ 2))) := by
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.min (measurable_id'.pow_const 2)
  have hmap : (∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2)) ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ)))
      = ∫⁻ z : ℝ≥0, ENNReal.ofReal (min 1 ((z : ℝ) ^ 2)) ∂T.jumps :=
    MeasureTheory.lintegral_map hmeas_int hmeas
  have hle : ∀ z : ℝ≥0,
      ENNReal.ofReal (min 1 ((z : ℝ) ^ 2)) ≤ min 1 ((z : ℝ≥0∞) ^ 2) := by
    intro z
    apply le_min
    · rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · rw [← ENNReal.ofReal_coe_nnreal]
      calc ENNReal.ofReal (min 1 ((z : ℝ) ^ 2))
          ≤ ENNReal.ofReal (((z : ℝ)) ^ 2) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = (ENNReal.ofReal (z : ℝ)) ^ 2 :=
            ENNReal.ofReal_pow z.2 2
  have hint : (∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2))
      ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ))) < ⊤ := by
    rw [hmap]
    exact lt_of_le_of_lt (MeasureTheory.lintegral_mono hle) T.second_order_integrable
  exact ⟨⟨h0, hint⟩, hIio⟩
