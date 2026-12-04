-- Prove2me | solution 2 for GlobalTheory.T.degree_rational_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:24:57.187837+00:00
-- url     : https://prove2.me/submissions/7da5cb17-89b7-4bf3-ab60-d6c8cafe1072

import Mathlib
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspaceStatement
import Theorems.hex_34.hex_ee.Thm_GlobalTheory_CompanionTheory_Degree_degRat_of_degBasisG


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
theorem _root_.solution : DegBasisG → DegRat := by
  first | exact @GlobalTheory.CompanionTheory.Degree.degRat_of_degBasisG | exact GlobalTheory.CompanionTheory.Degree.degRat_of_degBasisG | (intros; apply GlobalTheory.CompanionTheory.Degree.degRat_of_degBasisG <;> assumption)
end _root_.GlobalTheory.T
