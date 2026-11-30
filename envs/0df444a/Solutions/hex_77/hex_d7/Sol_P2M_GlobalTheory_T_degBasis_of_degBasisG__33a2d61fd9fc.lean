-- Prove2me | solution 1 for P2M_GlobalTheory_T_degBasis_of_degBasisG__33a2d61fd9fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:42.827083+00:00
-- url     : https://prove2.me/submissions/9e8342f4-8c3a-403d-8d39-42796968accf

import Mathlib
import Definitions.hex_d6.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegBasisOfDegBasisG
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_87.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegBasisOfDegBasisGStatement
import Theorems.hex_f9.hex_25.Thm_GlobalTheory_CompanionTheory_DegreeBasis_degBasis_of_degBasisG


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
theorem _root_.solution : DegBasisG → DegBasis := by
  first | exact @GlobalTheory.CompanionTheory.DegreeBasis.degBasis_of_degBasisG | exact GlobalTheory.CompanionTheory.DegreeBasis.degBasis_of_degBasisG | (intros; apply GlobalTheory.CompanionTheory.DegreeBasis.degBasis_of_degBasisG <;> assumption)
end _root_.GlobalTheory.T
