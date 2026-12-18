-- Prove2me | solution 1 for GlobalTheory.T.pair_statement_of_height_alteration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:20:46.388555+00:00
-- url     : https://prove2.me/submissions/7a4b661e-4711-435d-9c28-cd35258e562b

import Mathlib
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlteration
import Mathlib
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Theorems.hex_b0.hex_e2.Thm_GlobalTheory_PairMain_pairSt
import Theorems.hex_3f.hex_89.Thm_GlobalTheory_PairTerm_pairSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.PairTerm.PairSt := by
  first | exact @GlobalTheory.PairTerm.pairSt | exact GlobalTheory.PairTerm.pairSt | (intros; apply GlobalTheory.PairTerm.pairSt <;> assumption)
end _root_.GlobalTheory.T
