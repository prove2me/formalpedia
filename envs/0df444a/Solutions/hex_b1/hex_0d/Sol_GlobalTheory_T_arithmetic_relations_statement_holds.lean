-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_relations_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T05:37:37.129479+00:00
-- url     : https://prove2.me/submissions/beaaf1a4-123b-46f8-9d23-e0953e84cc9f

import Mathlib
import Definitions.hex_e7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ArithmeticRelationsStatementHolds
import Definitions.hex_9b.hex_d3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_RelationsStatement
import Definitions.hex_19.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ArithmeticRelationsStatementHoldsStatement
import Theorems.hex_63.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Num_GoodModel_relations
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_TopRel_relations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.Num.RelationsStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.TopRel.relations | exact GlobalTheory.CompanionTheory.Ar.Num.TopRel.relations | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.TopRel.relations <;> assumption)
end _root_.GlobalTheory.T
