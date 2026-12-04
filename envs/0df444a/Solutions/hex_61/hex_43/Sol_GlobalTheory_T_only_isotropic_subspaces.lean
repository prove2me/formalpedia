-- Prove2me | solution 1 for GlobalTheory.T.only_isotropic_subspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:12.925858+00:00
-- url     : https://prove2.me/submissions/be26d16b-6d92-4e5e-b27e-4dc62a7f13a9

import Mathlib
import Definitions.hex_ba.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyIsotropicSubspaces
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_36.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyIsotropicSubspacesStatement
import Theorems.hex_12.hex_28.Thm_GlobalTheory_CompanionTheory_IsotropicDegreeBound_onlyIsotropic_of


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
theorem _root_.solution : OnlyStable → DegPairing → SizeBasic → OnlyIsotropic := by
  first | exact @GlobalTheory.CompanionTheory.IsotropicDegreeBound.onlyIsotropic_of | exact GlobalTheory.CompanionTheory.IsotropicDegreeBound.onlyIsotropic_of | (intros; apply GlobalTheory.CompanionTheory.IsotropicDegreeBound.onlyIsotropic_of <;> assumption)
end _root_.GlobalTheory.T
