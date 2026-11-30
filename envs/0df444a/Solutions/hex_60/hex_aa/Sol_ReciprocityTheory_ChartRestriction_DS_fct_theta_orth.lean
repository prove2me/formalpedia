-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_theta_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:00:17.025593+00:00
-- url     : https://prove2.me/submissions/57c27b71-32c5-4e54-b685-53eb2eb1f475

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_99.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_fct_rreg_inner
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding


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
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) {r : L2 ε}
    (horth : ∀ b, ⟪uniformisationL2 ε Ψ v₀ b, r⟫_ℂ = 0) (e p q : T.V) :
    ⟪uniformisationL2 ε Ψ v₀ q, fctTheta T r e p⟫_ℂ = 0 := by
  unfold fctTheta
  rw [← integral_inner (fct_integrable (fct_cont_integrand r e p))]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)).trans (integral_zero _ _)
  show ⟪uniformisationL2 ε Ψ v₀ q, ⟪T.op k e, p⟫_ℂ • rreg ε (S7.toMK k) r⟫_ℂ = 0
  have hq : uniformisationL2 ε Ψ v₀ q = rreg ε (S7.toMK k) (uniformisationL2 ε Ψ v₀ (T.op k⁻¹ q)) := by
    rw [rightRegular_datumEmbedding hP, ← ContinuousLinearMap.mul_apply, op_mul_inv, ContinuousLinearMap.one_apply]
  rw [inner_smul_right, hq, fct_rreg_inner (fct_toMK_mem k), horth, mul_zero]
end ReciprocityTheory.ChartRestriction.DS
