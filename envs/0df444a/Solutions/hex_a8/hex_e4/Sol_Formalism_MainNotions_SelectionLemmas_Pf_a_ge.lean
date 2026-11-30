-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.a_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:19:04.650153+00:00
-- url     : https://prove2.me/submissions/5e9f2700-5b0e-44a1-a2a0-16873183157f

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) : 32 * ((X.E₀ : ℝ) + X.mStar + 1) ≤ X.a := by
  have B := basics hX
  have hE : (0:ℝ) ≤ (X.E₀ : ℝ) + X.mStar + 1 := by positivity
  have hrK : (1:ℝ) ≤ ((r + K : ℕ) : ℝ) := by
    have h := B.k5
    unfold Dat.k at h
    linarith
  have hsq : (1:ℝ) ≤ ((r + K : ℕ) : ℝ) ^ 2 := one_le_pow₀ hrK
  have hq : (1:ℝ) ≤ X.Q ^ 2 := one_le_pow₀ B.Q1
  have hp : (1:ℝ) ≤ p := by linarith [B.p1]
  have hY := B.Y1
  have hNs := B.Ns1
  have h1 : (1:ℝ) ≤ (p : ℝ) * X.Y * ((r + K : ℕ) : ℝ) ^ 2 * X.Ns * X.Q ^ 2 := by
    have e1 : (1:ℝ) ≤ (p : ℝ) * X.Y := one_le_mul_of_one_le_of_one_le hp hY
    have e2 := one_le_mul_of_one_le_of_one_le e1 hsq
    have e3 := one_le_mul_of_one_le_of_one_le e2 hNs
    exact one_le_mul_of_one_le_of_one_le e3 hq
  have h2 := mul_le_mul_of_nonneg_right h1 hE
  have h3 := hX.P3
  nlinarith
end Formalism.MainNotions.SelectionLemmas.Pf
