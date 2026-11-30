-- Prove2me | solution 1 for GlobalTheory.T.highest_term_lemma_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:51.588154+00:00
-- url     : https://prove2.me/submissions/b5d05e39-941e-4871-a73b-e56c84f6f43b

import Mathlib
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaRealStatement
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_CompanionTheory_SpinBound_lemmaHT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.LemmaHT := by
  first | exact @GlobalTheory.CompanionTheory.SpinBound.lemmaHT | exact GlobalTheory.CompanionTheory.SpinBound.lemmaHT | (intros; apply GlobalTheory.CompanionTheory.SpinBound.lemmaHT <;> assumption)
end _root_.GlobalTheory.T
