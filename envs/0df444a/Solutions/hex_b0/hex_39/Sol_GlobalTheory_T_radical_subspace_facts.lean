-- Prove2me | solution 1 for GlobalTheory.T.radical_subspace_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:05.745659+00:00
-- url     : https://prove2.me/submissions/101f9d13-6c4c-4f04-b0a5-a9a7d9638847

import Mathlib
import Definitions.hex_c2.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RadicalSubspaceFacts
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f9.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RadicalSubspaceFactsStatement
import Theorems.hex_09.hex_61.Thm_GlobalTheory_CompanionTheory_RadicalForm_radical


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
theorem _root_.solution : Radical := by
  first | exact @GlobalTheory.CompanionTheory.RadicalForm.radical | exact GlobalTheory.CompanionTheory.RadicalForm.radical | (intros; apply GlobalTheory.CompanionTheory.RadicalForm.radical <;> assumption)
end _root_.GlobalTheory.T
