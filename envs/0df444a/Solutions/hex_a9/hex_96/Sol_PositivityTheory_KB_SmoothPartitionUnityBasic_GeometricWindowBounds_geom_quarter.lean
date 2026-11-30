-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geom_quarter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:44:15.060417+00:00
-- url     : https://prove2.me/submissions/9e511d79-b8c2-4611-8f22-fbbbb883bc98

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
theorem _root_.solution (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
  have hp : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
  linarith
end PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
