-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_ideal_eq_top_68d35c544590
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:02.658873+00:00
-- url     : https://prove2.me/submissions/68e39424-d094-4236-82c7-080482f6aa6a

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
theorem _root_.solution {R : Type*} [CommRing R] {k : ℕ} (f c : Fin k → R)
    (hsum : ∑ l, c l * f l = 1) (J : Ideal R) (hJ : ∀ l, ∃ n : ℕ, f l ^ n ∈ J) : J = ⊤ := by
  choose n hn using hJ
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [eq_top_iff, ← Ideal.span_pow_eq_top _ hspan (∑ l, n l), Ideal.span_le]
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  have hle : n l ≤ ∑ l, n l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  show f l ^ (∑ l, n l) ∈ J
  rw [← Nat.add_sub_cancel' hle, pow_add]
  exact J.mul_mem_right _ (hn l)
end GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag
