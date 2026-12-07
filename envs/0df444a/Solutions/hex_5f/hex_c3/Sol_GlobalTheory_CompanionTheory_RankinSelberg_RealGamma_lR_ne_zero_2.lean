-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.lR_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:59.728092+00:00
-- url     : https://prove2.me/submissions/37117020-005e-402c-b887-24c68109bead

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_32.hex_4f.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaC_ne_zero
import Theorems.hex_bb.hex_fd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_shift_re_pos
import Theorems.hex_45.hex_51.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_tail_re_pos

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
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) (δ : Bool) {s : ℂ} (hs : 0 < s.re) : Ad3.lR k δ s ≠ 0 :=
  mul_ne_zero (gammaC_ne_zero (shift_re_pos hk hs)) (Gammaℝ_ne_zero_of_re_pos (tail_re_pos δ hs))
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
