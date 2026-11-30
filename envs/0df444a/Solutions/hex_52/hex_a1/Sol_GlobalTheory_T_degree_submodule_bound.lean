-- Prove2me | solution 1 for GlobalTheory.T.degree_submodule_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:21:19.670634+00:00
-- url     : https://prove2.me/submissions/55f1022d-7d06-49d2-a8bb-0795e53a5891

import Mathlib
import Definitions.hex_6c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeSubmoduleBound
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeSubmoduleBoundStatement
import Theorems.hex_0a.hex_6d.Thm_GlobalTheory_CompanionTheory_DegreeSubmod_degSubmod_of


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
theorem _root_.solution : WedgeF → WedgeI → WedgeSub → FinSupp → DegBasisG → TwoBases → DegSubmod := by
  first | exact @GlobalTheory.CompanionTheory.DegreeSubmod.degSubmod_of | exact GlobalTheory.CompanionTheory.DegreeSubmod.degSubmod_of | (intros; apply GlobalTheory.CompanionTheory.DegreeSubmod.degSubmod_of <;> assumption)
end _root_.GlobalTheory.T
