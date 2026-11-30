-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_cutoff_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:30.440732+00:00
-- url     : https://prove2.me/submissions/fd3cff30-28a5-43bd-a2ec-0acb1eea0d1f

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
theorem _root_.solution {χ : EuclideanSpace ℝ (Fin n) → ℝ} (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖((χ x : ℂ)) ^ s‖ = χ x ^ s := by
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (h01 x).1]
end GroundTheory.Automorphic.Sobolev
