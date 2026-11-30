-- Prove2me | solution 1 for GlobalTheory.LogJacobian.exists_integral_invariant_derivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:21.858625+00:00
-- url     : https://prove2.me/submissions/aef0b1d8-9334-4642-a851-4b7b242dc704

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Theorems.hex_a0.hex_41.Thm_GlobalTheory_LogJacobian_jacEntry_int
import Theorems.hex_f4.hex_8d.Thm_GlobalTheory_LogJacobian_pderiv_expOf
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_formalGroupExp_twoSided_inverse_unique
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LogJacobian
namespace GlobalTheory.LogJacobian
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (d : ℕ) (G : LogFGL v d), ∃ D : Fin d → Fin d → MvPowerSeries (Fin d) C, (∀ k l, MvIsInt v (D k l)) ∧ ∀ (f : MvPowerSeries (Fin d) C) (k : Fin d) (α : Fin d →₀ ℕ), ((α k : C) + 1) * coeff (α + Finsupp.single k 1) (subst (expOf G) f) = coeff α (subst (expOf G) (∑ l, D k l * (show MvPowerSeries (Fin d) C from fun β => ((β l : C) + 1) * coeff (β + Finsupp.single l 1) f))) := by
  intro C _ _ v d G
  refine ⟨jacEntry G, jacEntry_int G, fun f k α => ?_⟩
  obtain ⟨⟨hE0, -⟩, -, -⟩ := GlobalTheory.T.formalGroupExp_twoSided_inverse_unique C v d G
  have hE : HasSubst (expOf G) := hasSubst_of_constantCoeff_zero hE0
  have hP : ∀ l, (show MvPowerSeries (Fin d) C from
      fun β => ((β l : C) + 1) * coeff (β + Finsupp.single l 1) f) = pderiv C l f := by
    intro l; ext β; rw [coeff_pderiv, mul_comm]; rfl
  simp only [hP]
  rw [mul_comm, ← coeff_pderiv, ReciprocityTheory.ChartRestriction.G.TB.LogPf.pderiv_subst hE0]
  simp only [pderiv_expOf]
  congr 1
  rw [← substAlgHom_apply hE, map_sum]
  simp only [map_mul, substAlgHom_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _
end GlobalTheory.LogJacobian
