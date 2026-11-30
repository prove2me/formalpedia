-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_theta_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:25.916494+00:00
-- url     : https://prove2.me/submissions/76c35f30-15b9-4b97-9b97-cd62064c78aa

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_70.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_fct_op_inner
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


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
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (r : L2 ε) (e p : T.V) (k' : S7.KG ε) :
    fctTheta T r e (T.op k' p) = rreg ε (S7.toMK k') (fctTheta T r e p) := by
  unfold fctTheta
  conv_lhs => rw [← integral_mul_left_eq_self _ k']
  rw [← ContinuousLinearMap.integral_comp_comm _ (fct_integrable (fct_cont_integrand r e p))]
  congr 1
  funext k
  rw [op_mul, ContinuousLinearMap.mul_apply, fct_op_inner, map_smul]
  congr 1
  show rreg ε (S7.toMK k' * S7.toMK k) r = _
  rw [(rreg_isURepOn ε).1.2 _ (fct_toMK_mem k') _ (fct_toMK_mem k)]
  rfl
end ReciprocityTheory.ChartRestriction.DS
