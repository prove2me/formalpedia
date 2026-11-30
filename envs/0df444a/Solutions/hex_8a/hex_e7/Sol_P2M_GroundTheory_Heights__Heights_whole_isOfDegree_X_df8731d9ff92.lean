-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_whole_isOfDegree_X_df8731d9ff92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T05:12:21.968112+00:00
-- url     : https://prove2.me/submissions/d92b546d-55a5-427d-9ae1-11c5e1e9f31a

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_44.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Examples
import Definitions.hex_2c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightObjects
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (n)
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution : (ArithVariety.whole fun _ : Unit ↦ 0).IsOfDegree (fun _ ↦ 1)
    ((ArithVariety.whole fun _ : Unit ↦ 0).mkF (X ⟨(), 0⟩)) := by
  refine ⟨X ⟨(), 0⟩, 1, fun _ ↦ 1, 0, ?_, isWeightedHomogeneous_one ℤ _, fun k ↦ by simp, ?_, by simp⟩
  · have := isWeightedHomogeneous_X ℤ (coordDeg fun _ : Unit ↦ 0) ⟨(), 0⟩
    convert this using 1
    funext u
    cases u
    simp [coordDeg]
  · exact (Ideal.ne_top_iff_one _).mp (ArithVariety.whole _).isPrime.ne_top
end GroundTheory.Heights₂.Heights
