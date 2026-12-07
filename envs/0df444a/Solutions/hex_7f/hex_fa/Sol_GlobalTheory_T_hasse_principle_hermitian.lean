-- Prove2me | solution 1 for GlobalTheory.T.hasse_principle_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:18.266604+00:00
-- url     : https://prove2.me/submissions/510960c9-871d-465b-856f-9467f0792adb

import Mathlib
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleHermitian
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_fd.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleHermitianStatement
import Theorems.hex_51.hex_22.Thm_GlobalTheory_CompanionTheory_SW_BaseHasse_hasse


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hasse := by
  first | exact @GlobalTheory.CompanionTheory.SW.BaseHasse.hasse | exact GlobalTheory.CompanionTheory.SW.BaseHasse.hasse | (intros; apply GlobalTheory.CompanionTheory.SW.BaseHasse.hasse <;> assumption)
end _root_.GlobalTheory.T
