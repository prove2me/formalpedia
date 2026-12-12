-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Ar.forty_eight_bound_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:18.08272+00:00
-- url     : https://prove2.me/submissions/4ab4be10-f557-4133-9836-7c0fe5f5bc13

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.PairMembershipBlocks.Ar
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
theorem _root_.solution (Y k N P : ℝ) (hY : 2 ≤ Y) (hk : 1 ≤ k) (hN : 1 ≤ N) (h : 256 * k ^ 2 * N * Y ^ 2 ≤ P) :
    48 * (Y * k ^ 2) ≤ P := by
  have h1 : 256 * k ^ 2 * Y ^ 2 ≤ 256 * k ^ 2 * N * Y ^ 2 := by
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 256 * k ^ 2 * Y ^ 2) (by linarith : (0:ℝ) ≤ N - 1)]
  have h2 : 48 * (Y * k ^ 2) ≤ 256 * k ^ 2 * Y ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith : (0:ℝ) ≤ Y)) (by linarith : (0:ℝ) ≤ 256 * Y - 48)]
  linarith
end Formalism.MainNotions.PairMembershipBlocks.Ar
