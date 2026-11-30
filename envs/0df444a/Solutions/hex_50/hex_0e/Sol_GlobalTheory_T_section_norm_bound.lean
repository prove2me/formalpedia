-- Prove2me | solution 1 for GlobalTheory.T.section_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:30.531147+00:00
-- url     : https://prove2.me/submissions/4bb34eba-21fc-462b-accd-073b9bd84161

import Mathlib
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_72.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBoundStatement
import Theorems.hex_99.hex_e1.Thm_GlobalTheory_CompanionTheory_SecBd_secBound_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.Fc.SecBound := by
  first | exact @GlobalTheory.CompanionTheory.SecBd.secBound_main | exact GlobalTheory.CompanionTheory.SecBd.secBound_main | (intros; apply GlobalTheory.CompanionTheory.SecBd.secBound_main <;> assumption)
end _root_.GlobalTheory.T
