-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memLp_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:24.107185+00:00
-- url     : https://prove2.me/submissions/b79fe430-ed90-49d1-8068-15fce8d8ed79

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep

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
theorem _root_.solution {ι : Type*} (T : Finset ι) (c : ι → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hG : ∀ t ∈ T, MemLp (G t) 2 volume) :
    MemLp (fun x ↦ ∑ t ∈ T, c t * G t x) 2 volume :=
  memLp_finsetSum T fun t ht ↦ (hG t ht).const_mul _
end GroundTheory.Automorphic.Sobolev
