-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_iteratedFDeriv_le_hsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:08:58.171949+00:00
-- url     : https://prove2.me/submissions/8b55e2e6-78cf-468c-b888-505595913816

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_38.hex_12.Thm_GroundTheory_Automorphic_Sobolev_norm_le_sqrt_sum_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ hsD k f x :=
  norm_le_sqrt_sum_basis _
end GroundTheory.Automorphic.Sobolev
