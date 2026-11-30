-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.eq_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:00:06.844593+00:00
-- url     : https://prove2.me/submissions/c56c39cb-3a3b-48b3-b072-5d321c5806a2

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
theorem _root_.solution {ε x : SignType} (h : ε ≠ 0) (h0 : x ≠ 0) (h1 : x ≠ -ε) : x = ε := by
  revert h h0 h1; cases ε <;> cases x <;> decide
end GlobalTheory.CompanionTheory.SignChain
