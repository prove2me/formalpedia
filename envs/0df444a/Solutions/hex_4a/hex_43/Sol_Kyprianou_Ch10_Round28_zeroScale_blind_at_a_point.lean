-- Prove2me | solution 1 for Kyprianou.Ch10.Round28.zeroScale_blind_at_a_point
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T19:38:19.532486+00:00
-- url     : https://prove2.me/submissions/ce26fbdf-4257-4ccb-be03-60fbf0b8448a

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (T : Mechanism.Parameters) (W : Time → ℝ) (h : IsZeroScaleFunction T W) (a : Time),
      0 < a →
      ∃ W' : Time → ℝ,
        IsZeroScaleFunction T W' ∧ W' a = 0 ∧ (∀ z, z ≠ a → W' z = W z) := by
  intro T W h a ha
  refine ⟨fun z : Time => if z = a then 0 else W z, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro y
      by_cases hy : y = a
      · simp [hy]
      · simp only [if_neg hy]
        exact h.1 y
    · intro theta htheta
      have he := h.2 theta htheta
      have hfun : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Set.Ioi (0 : ℝ) →
            (ENNReal.ofReal (Real.exp (-((theta : ℝ) * y))) *
              ENNReal.ofReal ((fun z : Time => if z = a then 0 else W z) (Real.toNNReal y))) =
            (ENNReal.ofReal (Real.exp (-((theta : ℝ) * y))) *
              ENNReal.ofReal (W (Real.toNNReal y))) := by
        filter_upwards [Measure.ae_ne (volume : Measure ℝ) (a : ℝ)] with y hy
        intro _
        have hto : Real.toNNReal y ≠ a := by
          intro hcon
          have hiff : Real.toNNReal y = a ↔ y = (a : ℝ) :=
            Real.toNNReal_eq_iff_eq_coe (show a ≠ 0 by exact ne_of_gt ha)
          exact hy (hiff.mp hcon)
        simp [hto]
      have hcong : (∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-((theta : ℝ) * y))) *
                ENNReal.ofReal ((fun z : Time => if z = a then 0 else W z) (Real.toNNReal y)) ∂
              (volume : Measure ℝ)) =
            (∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-((theta : ℝ) * y))) *
                ENNReal.ofReal (W (Real.toNNReal y)) ∂ (volume : Measure ℝ)) :=
        setLIntegral_congr_fun_ae measurableSet_Ioi hfun
      rw [hcong]
      exact he
  · simp
  · intro z hz
    simp [hz]
