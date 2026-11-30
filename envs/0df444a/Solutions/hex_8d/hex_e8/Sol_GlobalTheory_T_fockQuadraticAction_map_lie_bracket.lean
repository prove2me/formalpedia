-- Prove2me | solution 1 for GlobalTheory.T.fockQuadraticAction_map_lie_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:50.82014+00:00
-- url     : https://prove2.me/submissions/96bbe749-9352-4ad5-b608-eeb27884e18c

import Mathlib
import Definitions.hex_a2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracket
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_e3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracketStatement
import Theorems.hex_c1.hex_41.Thm_GlobalTheory_FockLie_omAct_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q r s : ℕ) (Y Z : Matrix (Ln p q r s) (Ln p q r s) ℂ), omAct p q r s (Y * Z - Z * Y) = omAct p q r s Y * omAct p q r s Z - omAct p q r s Z * omAct p q r s Y := by
  first | exact @GlobalTheory.FockLie.omAct_lie | exact GlobalTheory.FockLie.omAct_lie | (intros; apply GlobalTheory.FockLie.omAct_lie <;> assumption)
end _root_.GlobalTheory.T
