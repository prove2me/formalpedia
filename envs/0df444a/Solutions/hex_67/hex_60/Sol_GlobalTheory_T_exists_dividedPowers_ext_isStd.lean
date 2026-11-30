-- Prove2me | solution 1 for GlobalTheory.T.exists_dividedPowers_ext_isStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:05.0257+00:00
-- url     : https://prove2.me/submissions/8dbddb81-8765-442f-8f9e-f7f2bdf1c565

import Mathlib
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStd
import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_98.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdStatement
import Theorems.hex_20.hex_70.Thm_GlobalTheory_PDA_PDPoly_exists_isStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (Q : PDPoly B), ∃ η : DividedPowers (Q.ext J), Q.IsStd δ η := by
  first | exact @GlobalTheory.PDA.PDPoly.exists_isStd | exact GlobalTheory.PDA.PDPoly.exists_isStd | (intros; apply GlobalTheory.PDA.PDPoly.exists_isStd <;> assumption)
end _root_.GlobalTheory.T
