-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hsOp_ge_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:17.969954+00:00
-- url     : https://prove2.me/submissions/d49f0ffb-7d1e-4f27-af7e-0968b7a846b8

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
import Theorems.hex_d6.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_sum_norm_adjoint_sq_eq_hsOp
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ec.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_KType_continuous_op
import Theorems.hex_63.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_KType_norm_op_apply
import Theorems.hex_98.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_integrable_dk_of_continuous
import Theorems.hex_e2.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_kschur_coef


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
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (A : T.V →L[ℂ] T.V) :
    (Module.finrank ℂ T.V : ℝ) * ∫ k, ‖⟪T.op k T.w, A (T.op k T.w)⟫_ℂ‖ ^ 2 ∂(dk ε) ≤ hsOp A := by
  set b := stdOrthonormalBasis ℂ T.V
  set B := ContinuousLinearMap.adjoint A
  have hc : Continuous fun k : KG ε => T.op k T.w := (KType_continuous_op T).clm_apply continuous_const
  have hpt : ∀ k : KG ε, ‖⟪T.op k T.w, A (T.op k T.w)⟫_ℂ‖ ^ 2 ≤ ∑ i, ‖⟪B (b i), T.op k T.w⟫_ℂ‖ ^ 2 := by
    intro k
    have hn : ‖T.op k T.w‖ = 1 := by rw [KType_norm_op_apply, T.w_norm]
    have e : ∑ i, ‖⟪B (b i), T.op k T.w⟫_ℂ‖ ^ 2 = ‖A (T.op k T.w)‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right]
      refine sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [e]
    have := norm_inner_le_norm (𝕜 := ℂ) (T.op k T.w) (A (T.op k T.w))
    rw [hn, one_mul] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hI1 : Integrable (fun k : KG ε => ‖⟪T.op k T.w, A (T.op k T.w)⟫_ℂ‖ ^ 2) (dk ε) :=
    integrable_dk_of_continuous ((continuous_inner.comp (hc.prodMk (A.continuous.comp hc))).norm.pow 2)
  have hI2 : ∀ i, Integrable (fun k : KG ε => ‖⟪B (b i), T.op k T.w⟫_ℂ‖ ^ 2) (dk ε) := fun i =>
    integrable_dk_of_continuous ((continuous_const.inner hc).norm.pow 2)
  have hmono := integral_mono hI1 (integrable_finsetSum _ fun i _ => hI2 i) hpt
  rw [integral_finsetSum _ fun i _ => hI2 i] at hmono
  have hd : (0 : ℝ) ≤ Module.finrank ℂ T.V := Nat.cast_nonneg _
  calc (Module.finrank ℂ T.V : ℝ) * ∫ k, ‖⟪T.op k T.w, A (T.op k T.w)⟫_ℂ‖ ^ 2 ∂(dk ε)
      ≤ (Module.finrank ℂ T.V : ℝ) * ∑ i, ∫ k, ‖⟪B (b i), T.op k T.w⟫_ℂ‖ ^ 2 ∂(dk ε) :=
        mul_le_mul_of_nonneg_left hmono hd
    _ = ∑ i, ‖B (b i)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [kschur_coef, T.w_norm, one_pow, one_mul]
    _ = hsOp A := sum_norm_adjoint_sq_eq_hsOp A
end ReciprocityTheory.ChartRestriction.DS
