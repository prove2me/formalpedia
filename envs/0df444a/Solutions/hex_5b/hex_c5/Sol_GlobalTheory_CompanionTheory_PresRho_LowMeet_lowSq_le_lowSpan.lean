-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.LowMeet.lowSq_le_lowSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:26:02.589948+00:00
-- url     : https://prove2.me/submissions/4c85656f-9ccc-4d1d-8204-8bdee3c8734c

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
import Theorems.hex_20.hex_20.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_isLower_simple
import Theorems.hex_27.hex_88.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_mul_sq_mem_lowSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho.LowMeet
theorem _root_.solution : lowSq n ≤ lowSpan n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, i, j, hv, hij, rfl⟩
  exact mul_sq_mem_lowSpan (isLower_simple hij) hv
end GlobalTheory.CompanionTheory.PresRho.LowMeet
