-- Prove2me | solution 1 for GlobalTheory.T.oddness_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:18:16.180182+00:00
-- url     : https://prove2.me/submissions/6c099e94-44be-4669-98a9-2ea4e6e8364c

import Mathlib
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_04.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHoldsStatement
import Theorems.hex_c2.hex_36.Thm_GlobalTheory_VacuumScalar_vacuum_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, odd4 D := by
  first | exact @GlobalTheory.VacuumScalar.vacuum_scalar | exact GlobalTheory.VacuumScalar.vacuum_scalar | (intros; apply GlobalTheory.VacuumScalar.vacuum_scalar <;> assumption)
end _root_.GlobalTheory.T
