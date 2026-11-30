-- Prove2me | solution 1 for GlobalTheory.AlgWtHW.MaxWeight.twoDiag_isDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:57:31.856345+00:00
-- url     : https://prove2.me/submissions/e74bc979-3119-4ac1-a6e2-1dd05ae77355

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_d8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightMaximizingWeightedSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.MaxWeight
namespace GlobalTheory.AlgWtHW.MaxWeight
theorem _root_.solution (n : ℕ) : (twoDiag n).val.IsDiag := Matrix.isDiag_diagonal _
end GlobalTheory.AlgWtHW.MaxWeight
