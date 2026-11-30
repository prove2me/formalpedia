-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:30:04.967702+00:00
-- url     : https://prove2.me/submissions/279919ce-a404-4356-baf6-2be1c6af0cd7

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_26.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_fct_trace_star
import Theorems.hex_94.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_fct_theta_zero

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
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) {r : L2 ε}
    (hr : r ∈ Hlam ε Ψ v₀) (horth : ∀ b, ⟪uniformisationL2 ε Ψ v₀ b, r⟫_ℂ = 0) (y : L2 ε) :
    ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪y, rreg ε (S7.toMK k) r⟫_ℂ ∂(S7.muK ε) = 0 := by
  set e := stdOrthonormalBasis ℂ T.V
  have hpt : ∀ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪y, rreg ε (S7.toMK k) r⟫_ℂ =
      ∑ a, ⟪y, ⟪T.op k (e a), e a⟫_ℂ • rreg ε (S7.toMK k) r⟫_ℂ := by
    intro k
    rw [fct_trace_star, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (inner_smul_right _ _ _).symm
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun a _ => fct_integrable
    (continuous_const.inner (fct_cont_integrand r (e a) (e a))))]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_inner (fct_integrable (fct_cont_integrand r (e a) (e a)))]
  show ⟪y, fctTheta T r (e a) (e a)⟫_ℂ = 0
  rw [fct_theta_zero hgap hP hv₀ hr horth, inner_zero_right]
end ReciprocityTheory.ChartRestriction.DS
