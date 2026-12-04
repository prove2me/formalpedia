-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBallMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:20.238391+00:00
-- url     : https://prove2.me/submissions/8c34fde8-754e-4775-9117-2820eea71e42

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (R : ℝ) : IsCompact (unipBallMat (K := K) (n := n) R) := by
  refine (isCompact_closedBall (1 : ArchMatrix K n) R).of_isClosed_subset ?_ fun A hA => ?_
  · exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
      (isClosed_eq ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const))
        continuous_const)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hA.1
end GroundTheory.Automorphic.CuspidalSpectrum
