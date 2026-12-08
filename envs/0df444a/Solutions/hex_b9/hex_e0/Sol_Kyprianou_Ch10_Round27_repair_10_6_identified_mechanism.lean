-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_6_identified_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:19:56.353398+00:00
-- url     : https://prove2.me/submissions/eee15d31-f592-463e-af46-e06763ec67c9

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1) := by
  exact Kyprianou.Ch10.result_10_6_v2
