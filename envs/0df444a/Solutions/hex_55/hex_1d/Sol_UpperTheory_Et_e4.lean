-- Prove2me | solution 1 for UpperTheory.Et.e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:47:28.094534+00:00
-- url     : https://prove2.me/submissions/33fb84c5-bdf7-4228-9623-8329f5ee522d

import Mathlib
import Definitions.hex_3e.hex_a3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleTopology
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroupStatement
import Definitions.hex_fb.hex_78.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_E4
import Theorems.hex_dc.hex_24.Thm_GlobalTheory_T_etale_descent_picard_group
import Theorems.hex_45.hex_e0.Thm_UpperTheory_Et_EtaleTopology_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Et
theorem _root_.solution : LateralTheory.E.EtaleChapterEFour := UpperTheory.Et.EtaleTopology.top GlobalTheory.T.etale_descent_picard_group
end UpperTheory.Et
