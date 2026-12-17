-- Prove2me | solution 1 for GlobalTheory.T.value_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:15.695489+00:00
-- url     : https://prove2.me/submissions/4a250f13-a21e-43e1-8161-273d8163b438

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHoldsStatement
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_FlatModel_valueSt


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
theorem _root_.solution : ValueSt := by
  first | exact @GlobalTheory.FlatModel.valueSt | exact GlobalTheory.FlatModel.valueSt | (intros; apply GlobalTheory.FlatModel.valueSt <;> assumption)
end _root_.GlobalTheory.T
