-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isMulRightInvariant_normOneGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:00:01.002216+00:00
-- url     : https://prove2.me/submissions/5197ee06-b7be-4645-98b4-3627a6919879

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Theorems.hex_e8.hex_b2.Thm_GroundTheory_Automorphic_RightCosetSpace_isMulRightInvariant_of_isFiniteMeasure_quotientMeasure
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  exact RightCosetSpace.isMulRightInvariant_of_isFiniteMeasure_quotientMeasure (rationalGLOne K n) μ
end GroundTheory.Automorphic.Reduction
