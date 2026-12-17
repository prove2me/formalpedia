-- Prove2me | solution 1 for GlobalTheory.T.density_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:39.140374+00:00
-- url     : https://prove2.me/submissions/01326927-5a0c-4a05-bea8-dd9688d705af

import Mathlib
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHolds
import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_c8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHoldsStatement
import Theorems.hex_3b.hex_eb.Thm_GlobalTheory_FlatModel_densSt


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
theorem _root_.solution : DensSt := by
  first | exact @GlobalTheory.FlatModel.densSt | exact GlobalTheory.FlatModel.densSt | (intros; apply GlobalTheory.FlatModel.densSt <;> assumption)
end _root_.GlobalTheory.T
