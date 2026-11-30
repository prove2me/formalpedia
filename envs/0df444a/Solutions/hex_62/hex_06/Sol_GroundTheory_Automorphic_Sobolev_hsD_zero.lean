-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:46.644915+00:00
-- url     : https://prove2.me/submissions/7d05a8cc-7228-4ebf-908e-ecd5cbabdf2a

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Theorems.hex_2e.hex_a0.Thm_GroundTheory_Automorphic_Sobolev_pdT_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    hsD 0 f x = ‖f x‖ := by
  rw [hsD, Fintype.sum_unique, pdT_zero, Real.sqrt_sq (norm_nonneg _)]
end GroundTheory.Automorphic.Sobolev
