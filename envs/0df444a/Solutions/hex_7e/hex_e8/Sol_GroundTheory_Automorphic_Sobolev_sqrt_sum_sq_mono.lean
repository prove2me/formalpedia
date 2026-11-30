-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:21:26.868455+00:00
-- url     : https://prove2.me/submissions/6e4f5dd9-72b7-4d54-be17-ffa278f24159

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Theorems.hex_2e.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono_abs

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
theorem _root_.solution {x y : ι → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ y i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, y i ^ 2) :=
  sqrt_sum_sq_mono_abs fun i ↦ by rw [abs_of_nonneg (h i).1]; exact (h i).2
end GroundTheory.Automorphic.Sobolev
