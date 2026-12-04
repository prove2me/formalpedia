-- Prove2me | solution 2 for GlobalTheory.T.degree_bounded_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:00:51.135421+00:00
-- url     : https://prove2.me/submissions/50f47a1c-b019-42dd-a957-a305eae9dcc6

import Mathlib
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_96.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasisStatement
import Theorems.hex_0c.hex_91.Thm_GlobalTheory_CompanionTheory_DegBound_degBdd_of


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
theorem _root_.solution : WedgeF → WedgeI → MulF → MulI → SzFin → FinSupp → LogAbsBasic → DegBasisG → DegBdd := by
  first | exact @GlobalTheory.CompanionTheory.DegBound.degBdd_of | exact GlobalTheory.CompanionTheory.DegBound.degBdd_of | (intros; apply GlobalTheory.CompanionTheory.DegBound.degBdd_of <;> assumption)
end _root_.GlobalTheory.T
