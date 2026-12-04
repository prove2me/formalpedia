-- Prove2me | solution 1 for GlobalTheory.Published.GlobalArtinReciprocity.heckeLAdicCharacter_and_principalIdealSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:58:27.393487+00:00
-- url     : https://prove2.me/submissions/028c78db-f791-434f-9c2b-0e23a19cf6a3

import Mathlib
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_38.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalIdealSt
import Definitions.hex_2a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeLAdicCharacterAndPrincipalIdealSt
import Theorems.hex_89.hex_85.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter
import Theorems.hex_1c.hex_89.Thm_GlobalTheory_Published_GlobalArtinReciprocity_principalIdealSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace GlobalArtinReciprocity
theorem _root_.solution :
    GlobalArtinReciprocity → HeckeLAdicCharacter ∧ PrincipalIdealSt :=
  fun h => ⟨h.heckeLAdicCharacter, h.principalIdealSt⟩
end GlobalArtinReciprocity
end GlobalTheory.Published
