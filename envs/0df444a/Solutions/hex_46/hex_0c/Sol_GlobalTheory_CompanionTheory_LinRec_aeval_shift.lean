-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRec.aeval_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:07:58.503957+00:00
-- url     : https://prove2.me/submissions/1dea67ef-1d0a-4344-8849-0b436adecba0

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
import Theorems.hex_76.hex_3f.Thm_GlobalTheory_CompanionTheory_LinRec_shift_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRec
namespace GlobalTheory.CompanionTheory.LinRec
theorem _root_.solution (p : ℂ[X]) (u : ℕ → ℂ) (i : ℕ) :
    aeval shift p u i = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u (i + j) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, shift_pow, smul_eq_mul]
end GlobalTheory.CompanionTheory.LinRec
