-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SignChain_neg_ne_zero__123e807fa262
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:31.565132+00:00
-- url     : https://prove2.me/submissions/8a962c0e-fc18-4835-a7be-13716730e781

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution {ε : SignType} (h : ε ≠ 0) : -ε ≠ 0 := by
  revert h; cases ε <;> decide
end GlobalTheory.CompanionTheory.SignChain
