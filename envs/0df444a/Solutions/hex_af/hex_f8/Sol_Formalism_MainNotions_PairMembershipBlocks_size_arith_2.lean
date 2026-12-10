-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.size_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:34.372221+00:00
-- url     : https://prove2.me/submissions/0e9f898f-ed2b-4c6e-96b4-c465147aa519

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (C k r N Q cS c0 e Y N1 : ℝ) (hC : 16 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 0 ≤ cS) (hc0 : 0 ≤ c0) (he : 0 ≤ e) (hY : 0 ≤ Y) (hN1 : 0 ≤ N1) (hN1' : N1 ≤ r * N) :
    16 * N1 * c0 * (Y * k ^ 2) * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + (r * N * c0 + e)) * Y := by
  have a1 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk (by norm_num)
  have a2 : Q ≤ Q ^ 5 := le_self_pow₀ hQ (by norm_num)
  have a3 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
  have a4 : N1 * c0 ≤ cS + (r * N * c0 + e) := by
    have := mul_le_mul_of_nonneg_right hN1' hc0
    linarith
  have b1 : 16 * k ^ 2 ≤ C * k ^ 3 := mul_le_mul hC a1 (by positivity) (by linarith)
  have b2 : 16 * k ^ 2 ≤ C * k ^ 3 * r ^ 2 := le_trans b1 (le_mul_of_one_le_right (by positivity) a3)
  have b3 : 16 * k ^ 2 ≤ C * k ^ 3 * r ^ 2 * N := le_trans b2 (le_mul_of_one_le_right (by positivity) hN)
  have b4 : 16 * k ^ 2 * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 := mul_le_mul b3 a2 (by linarith) (by positivity)
  have b5 : 16 * k ^ 2 * Q * (N1 * c0) ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + (r * N * c0 + e)) :=
    mul_le_mul b4 a4 (by positivity) (by positivity)
  have b6 := mul_le_mul_of_nonneg_right b5 hY
  calc 16 * N1 * c0 * (Y * k ^ 2) * Q = 16 * k ^ 2 * Q * (N1 * c0) * Y := by ring
    _ ≤ _ := b6
end Formalism.MainNotions.PairMembershipBlocks
