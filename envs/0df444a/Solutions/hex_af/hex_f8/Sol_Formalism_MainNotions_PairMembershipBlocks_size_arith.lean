-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.size_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T00:46:10.584466+00:00
-- url     : https://prove2.me/submissions/c67d796a-436f-412d-a44a-d72642351da2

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

theorem solution (C k r N Q cS c0 e Y N1 : ℝ) (hC : 16 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 0 ≤ cS) (hc0 : 0 ≤ c0) (he : 0 ≤ e) (hY : 0 ≤ Y) (hN1 : 0 ≤ N1) (hN1' : N1 ≤ r * N) :
    16 * N1 * c0 * (Y * k ^ 2) * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + (r * N * c0 + e)) * Y := by
  have hk0 : 0 ≤ k := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hrN : 1 ≤ r * N := by nlinarith
  have hk2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk (by norm_num)
  have hQ5 : Q ≤ Q ^ 5 := by simpa using pow_le_pow_right₀ hQ (show 1 ≤ 5 by norm_num)
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hS : r * N * c0 ≤ cS + (r * N * c0 + e) := by linarith
  have A : N1 * c0 ≤ r * N * c0 := mul_le_mul_of_nonneg_right hN1' hc0
  have B : r * N * c0 ≤ (r ^ 2 * N) * (cS + (r * N * c0 + e)) := by
    have h1 : r * N ≤ r ^ 2 * N := by nlinarith
    have h2 : 0 ≤ r * N * c0 := by positivity
    calc r * N * c0 ≤ r * N * (r * N * c0) := by nlinarith
      _ ≤ r ^ 2 * N * (cS + (r * N * c0 + e)) := by
        apply mul_le_mul h1 hS h2 (by positivity)
  have P : 0 ≤ Y * k ^ 2 * Q := by positivity
  calc 16 * N1 * c0 * (Y * k ^ 2) * Q = 16 * (N1 * c0) * (Y * k ^ 2 * Q) := by ring
    _ ≤ 16 * ((r ^ 2 * N) * (cS + (r * N * c0 + e))) * (Y * k ^ 2 * Q) := by gcongr 16 * ?_ * _; linarith
    _ ≤ C * ((r ^ 2 * N) * (cS + (r * N * c0 + e))) * (Y * k ^ 3 * Q ^ 5) := by
        have : 0 ≤ (r ^ 2 * N) * (cS + (r * N * c0 + e)) := by positivity
        gcongr
    _ = _ := by ring
