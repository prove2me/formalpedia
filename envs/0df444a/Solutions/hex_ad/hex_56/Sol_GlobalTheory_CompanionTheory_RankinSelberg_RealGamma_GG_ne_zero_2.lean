-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.GG_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:07.752607+00:00
-- url     : https://prove2.me/submissions/51d5dc66-feaa-4746-8ed1-b1b25236a489

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_32.hex_4f.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaC_ne_zero
import Theorems.hex_bb.hex_fd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_shift_re_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
namespace GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) : Ad3.R.GG k s ≠ 0 :=
  mul_ne_zero (gammaC_ne_zero hs) (gammaC_ne_zero (shift_re_pos hk hs))
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
