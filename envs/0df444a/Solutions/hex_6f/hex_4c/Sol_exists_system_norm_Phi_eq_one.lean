-- Prove2me | solution 1 for exists_system_norm_Phi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:28.441549+00:00
-- url     : https://prove2.me/submissions/60b200a2-3ee4-4b04-b931-a7dbff17436e

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_7e.hex_80.Thm_ShiftExample_norm_Phi_eq_one

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
theorem _root_.solution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U)
      (S : ALCS ℝ X U p), ∀ t : ℝ, 0 < t → ‖S.Φ t‖ = 1 :=
  ⟨Lp ℝ p muPlus, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance,
    shiftSystem hp, fun _ ht => norm_Phi_eq_one hp ht⟩
