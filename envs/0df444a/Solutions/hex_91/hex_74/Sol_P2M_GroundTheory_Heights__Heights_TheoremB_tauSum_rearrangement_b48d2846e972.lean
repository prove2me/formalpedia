-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_tauSum_rearrangement_b48d2846e972
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:52.109609+00:00
-- url     : https://prove2.me/submissions/629dc0b6-3d45-46d6-af3c-f8310b46f5cf

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_6d.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TauSumRearrangement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {ι : Type*} (s : Finset ι) (a c e : ℝ) (al be sh tot : ι → ℝ) :
    ∑ τ ∈ s, (((a - al τ) - (c - be τ)) * sh τ + (e - be τ) * tot τ) =
      (a - c) * ∑ τ ∈ s, sh τ + e * ∑ τ ∈ s, tot τ - ∑ τ ∈ s, (al τ - be τ) * sh τ -
        ∑ τ ∈ s, be τ * tot τ := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun τ _ => by ring
end GroundTheory.Heights₂.Heights.TheoremB
