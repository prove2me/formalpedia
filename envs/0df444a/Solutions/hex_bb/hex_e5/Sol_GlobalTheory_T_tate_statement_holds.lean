-- Prove2me | solution 1 for GlobalTheory.T.tate_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:10.686161+00:00
-- url     : https://prove2.me/submissions/33229386-406e-4df6-a9fb-1fa0e22355e4

import Mathlib
import Definitions.hex_0f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHoldsStatement
import Theorems.hex_80.hex_66.Thm_GlobalTheory_FlatModel_tateSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TateSt := by
  first | exact @GlobalTheory.FlatModel.tateSt | exact GlobalTheory.FlatModel.tateSt | (intros; apply GlobalTheory.FlatModel.tateSt <;> assumption)
end _root_.GlobalTheory.T
