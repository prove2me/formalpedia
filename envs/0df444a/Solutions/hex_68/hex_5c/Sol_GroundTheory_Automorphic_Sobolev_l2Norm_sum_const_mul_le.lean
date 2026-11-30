-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_sum_const_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:22.174953+00:00
-- url     : https://prove2.me/submissions/78179c64-7012-4a3b-af05-46457d624f43

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_af.hex_26.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_const_mul
import Theorems.hex_7c.hex_8e.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_finset_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {ι : Type*} (T : Finset ι) (c : ι → ℝ) (hc : ∀ t ∈ T, 0 ≤ c t)
    (G : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hG : ∀ t ∈ T, MemLp (G t) 2 volume) :
    l2n (fun x ↦ ∑ t ∈ T, c t * G t x) ≤ ∑ t ∈ T, c t * l2n (G t) := by
  refine (l2Norm_finset_sum_le T (fun t x ↦ c t * G t x) fun t ht ↦ (hG t ht).const_mul _).trans
    (Finset.sum_le_sum fun t ht ↦ ?_)
  rw [l2Norm_const_mul, abs_of_nonneg (hc t ht)]
end GroundTheory.Automorphic.Sobolev
