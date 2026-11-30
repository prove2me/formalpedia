-- Prove2me | solution 1 for Kyprianou.Ch07.unitOscillationTailSummable_of_finiteMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:22:05.199495+00:00
-- url     : https://prove2.me/submissions/7d1f9e04-9134-423e-ab5c-d974a74efa80

import Mathlib.Probability.StrongLaw
import Theorems.hex_3d.hex_b0.Thm_Kyprianou_Ch07_Bridges_stationaryMaximalUnitIncrementLaw
import Theorems.hex_f8.hex_61.Thm_Kyprianou_Ch07_finiteMeanMaximalUnitOscillationsIntegrable
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Omega → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hMoment : Integrable (fun omega => |X 1 omega|) P) :
    ∀ k : ℕ, (∑' n : ℕ,
      P {omega : Omega | ((k : ℝ) + 1)⁻¹ * (n : ℝ) ≤
        |Kyprianou.Ch07.maximalUnitIncrement X n omega|}) ≠ ⊤ := by
  intro k
  let M := Kyprianou.Ch07.maximalUnitIncrement X
  obtain ⟨hm, hl⟩ := Kyprianou.Ch07.Bridges.stationaryMaximalUnitIncrementLaw P X hX
  have hi : Integrable (M 0) P :=
    Kyprianou.Ch07.finiteMeanMaximalUnitOscillationsIntegrable P X hX hMoment 0
  let c : ℝ := (k : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let Y : Omega → ℝ := fun w => c * |M 0 w| + 1
  have hy : Integrable Y P := hi.abs.const_mul c |>.add (integrable_const 1)
  letI : MeasureSpace Omega := { ‹MeasurableSpace Omega› with volume := P }
  haveI : IsProbabilityMeasure (volume : Measure Omega) := inferInstanceAs (IsProbabilityMeasure P)
  have hnonneg : 0 ≤ Y := fun w => by dsimp [Y]; positivity
  have ht : (∑' n : ℕ, P {w | Y w ∈ Ioi (n : ℝ)}) < ⊤ :=
    ProbabilityTheory.tsum_prob_mem_Ioi_lt_top hy hnonneg
  apply ne_of_lt
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) ht
  let B : Set ℝ := {z | c⁻¹ * (n : ℝ) ≤ |z|}
  have hB : MeasurableSet B := measurableSet_le measurable_const measurable_id.abs
  change P (M n ⁻¹' B) ≤ P {w | Y w ∈ Ioi (n : ℝ)}
  rw [← Measure.map_apply_of_aemeasurable (hm n) hB, hl n,
    Measure.map_apply_of_aemeasurable (hm 0) hB]
  apply measure_mono
  intro w hw
  change c⁻¹ * (n : ℝ) ≤ |M 0 w| at hw
  change (n : ℝ) < c * |M 0 w| + 1
  have hh := mul_le_mul_of_nonneg_left hw hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh
  linarith
