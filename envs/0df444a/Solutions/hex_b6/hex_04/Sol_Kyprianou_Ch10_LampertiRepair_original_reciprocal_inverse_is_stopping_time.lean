-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:19:32.155593+00:00
-- url     : https://prove2.me/submissions/ca78e0f0-db46-47bc-b85f-344064e5dc7b

import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (u : Mass)
    (F : Filtration Time m) (hF : ∀ t, levyNaturalPast X t ≤ F t)
    :
    IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  exact ((hF r).trans ((Filtration.le_rightCont F) r)) _ (Kyprianou.Ch10.Bridges.reciprocal_inverse_before_natural_past X hX u r)
