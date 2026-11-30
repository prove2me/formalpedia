-- Prove2me | solution 1 for GlobalTheory.T.autInst_degree_rootDiscriminant_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:52.427478+00:00
-- url     : https://prove2.me/submissions/aea9a6dd-b582-417b-8742-029c67ef89b3

import Mathlib
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRank
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_FlagMeas_instance_numbers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ I : AutInst, Formalism.HermitianLatticesTheory.fDeg I.E = I.f ∧ 2 * Formalism.HermitianLatticesTheory.vInv I.E = I.rd ∧ 1 ≤ I.rd ∧ 1 ≤ I.f ∧ Fintype.card (InfinitePlace I.F) = I.f ∧ ∀ p q, HasSig I p q → p + q = I.n := by
  first | exact @GlobalTheory.FlagMeas.instance_numbers | exact GlobalTheory.FlagMeas.instance_numbers | (intros; apply GlobalTheory.FlagMeas.instance_numbers <;> assumption)
end _root_.GlobalTheory.T
