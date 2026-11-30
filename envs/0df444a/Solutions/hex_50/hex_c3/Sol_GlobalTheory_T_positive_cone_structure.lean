-- Prove2me | solution 1 for GlobalTheory.T.positive_cone_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:41.406132+00:00
-- url     : https://prove2.me/submissions/98e0f67b-94e4-48d1-b4af-d909f372b42d

import Mathlib
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_90.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructureStatement
import Theorems.hex_a5.hex_50.Thm_GlobalTheory_CompanionTheory_ConeHaar_coneSt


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
theorem _root_.solution : PositivityTheory.RgBcC.ConeSt := by
  first | exact @GlobalTheory.CompanionTheory.ConeHaar.coneSt | exact GlobalTheory.CompanionTheory.ConeHaar.coneSt | (intros; apply GlobalTheory.CompanionTheory.ConeHaar.coneSt <;> assumption)
end _root_.GlobalTheory.T
