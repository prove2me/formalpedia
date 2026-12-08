-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_2_measurable_killing
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:14:24.437586+00:00
-- url     : https://prove2.me/submissions/d3fdc55d-7374-46d6-9184-3fa08d29a6f4

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_7a.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_theorem_10_2_measurable_killing_v2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
-- CARD-PREAMBLE-END

theorem solution :
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      (Measurable kill → StageDPathwise.theorem10_2_forward_pathwise X kill T) ∧
        StageDPathwise.theorem10_2_reverse_extended T := by
  exact Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2
