-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:04:58.047017+00:00
-- url     : https://prove2.me/submissions/4a0c8cc2-2ab6-4cd6-8972-accdd0109da2

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff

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
open scoped ContDiff Nat
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (c : ℝ) (x : ι → ℝ) :
    Real.sqrt (∑ i, (c * x i) ^ 2) = |c| * Real.sqrt (∑ i, x i ^ 2) := by
  have : ∑ i, (c * x i) ^ 2 = c ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
end GroundTheory.Automorphic.Sobolev
