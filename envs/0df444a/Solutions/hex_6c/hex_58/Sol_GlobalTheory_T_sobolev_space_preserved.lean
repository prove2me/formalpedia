-- Prove2me | solution 1 for GlobalTheory.T.sobolev_space_preserved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:45:11.894749+00:00
-- url     : https://prove2.me/submissions/b4aca6ff-6f4d-4741-b5a6-c7b0b6263cfd

import Mathlib
import Definitions.hex_c2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreserved
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreservedStatement
import Theorems.hex_23.hex_4f.Thm_GlobalTheory_CompanionTheory_PresSobA_presSob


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
theorem _root_.solution : PositivityTheory.RgBcC.Fc.PresSob := by
  first | exact @GlobalTheory.CompanionTheory.PresSobA.presSob | exact GlobalTheory.CompanionTheory.PresSobA.presSob | (intros; apply GlobalTheory.CompanionTheory.PresSobA.presSob <;> assumption)
end _root_.GlobalTheory.T
