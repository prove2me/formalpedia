-- Prove2me | solution 1 for GlobalTheory.T.elliptic_term_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:22:04.179017+00:00
-- url     : https://prove2.me/submissions/ed2201f5-2f50-40fc-9a83-73ccaef3239a

import Mathlib
import Definitions.hex_c4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropic
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropicStatement
import Theorems.hex_cb.hex_81.Thm_GlobalTheory_CompanionTheory_EllIso_ellTerm_of_onlyIsotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : OnlyIsotropic → EllTerm := by
  first | exact @GlobalTheory.CompanionTheory.EllIso.ellTerm_of_onlyIsotropic | exact GlobalTheory.CompanionTheory.EllIso.ellTerm_of_onlyIsotropic | (intros; apply GlobalTheory.CompanionTheory.EllIso.ellTerm_of_onlyIsotropic <;> assumption)
end _root_.GlobalTheory.T
