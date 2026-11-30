-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_op_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:56:30.46872+00:00
-- url     : https://prove2.me/submissions/c8f9e545-d569-47cf-add6-7bfe1a3b3f29

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (T : S7.KType ε Λ) (k : S7.KG ε) (x y : T.V) :
    ⟪T.op k x, T.op k y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem (T.τ k).2,
    ContinuousLinearMap.one_apply]
end ReciprocityTheory.ChartRestriction.DS
