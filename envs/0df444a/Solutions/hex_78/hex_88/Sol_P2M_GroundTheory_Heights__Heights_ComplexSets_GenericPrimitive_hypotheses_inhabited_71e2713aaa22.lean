-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexSets_GenericPrimitive_hypotheses_inhabited_71e2713aaa22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:04:22.689423+00:00
-- url     : https://prove2.me/submissions/42323b46-edac-4a32-a313-50b237b4aef8

import Mathlib
import Definitions.hex_2a.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGenericPrimitive
import Theorems.hex_03.hex_27.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_adjoin_real_I_9c9fbb68a128

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
noncomputable section
namespace GroundTheory.Heights₂.Heights.ComplexSets
namespace GenericPrimitive
theorem _root_.solution :
    IsScalarTower ℚ ℝ ℂ ∧ FiniteDimensional ℝ ℂ ∧ Algebra.IsSeparable ℝ ℂ ∧
      IntermediateField.adjoin ℝ (Set.range ![Complex.I]) = ⊤ := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  exact adjoin_real_I
end GenericPrimitive
end GroundTheory.Heights₂.Heights.ComplexSets
