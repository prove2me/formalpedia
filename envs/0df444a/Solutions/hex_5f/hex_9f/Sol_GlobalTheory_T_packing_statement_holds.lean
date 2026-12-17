-- Prove2me | solution 1 for GlobalTheory.T.packing_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:04.931874+00:00
-- url     : https://prove2.me/submissions/626b7b20-598e-493b-ba28-7470bb52178c

import Mathlib
import Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_1d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHoldsStatement
import Theorems.hex_df.hex_d3.Thm_GlobalTheory_FlatModel_packSt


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
theorem _root_.solution : PackSt := by
  first | exact @GlobalTheory.FlatModel.packSt | exact GlobalTheory.FlatModel.packSt | (intros; apply GlobalTheory.FlatModel.packSt <;> assumption)
end _root_.GlobalTheory.T
