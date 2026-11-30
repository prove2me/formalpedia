-- Prove2me | solution 1 for GlobalTheory.T.divisorsOfConstantsAllPrimes_of_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:06.455677+00:00
-- url     : https://prove2.me/submissions/ac006195-7aaf-43ad-b915-4a61d195fdc3

import Mathlib
import Definitions.hex_d5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsAllPrimesOfClosedFibre
import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsAllPrimesOfClosedFibreStatement
import Theorems.hex_a6.hex_71.Thm_GlobalTheory_VertUnits_divConstAll_of_divConstLocal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.VertUnits.DivConstLocal → GlobalTheory.VertUnits.DivConstAll := by
  first | exact @GlobalTheory.VertUnits.divConstAll_of_divConstLocal | exact GlobalTheory.VertUnits.divConstAll_of_divConstLocal | (intros; apply GlobalTheory.VertUnits.divConstAll_of_divConstLocal <;> assumption)
end _root_.GlobalTheory.T
