-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthLeContent.coeff_single_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:05:14.985054+00:00
-- url     : https://prove2.me/submissions/a8c0e706-2324-46ea-99d3-7a16c4b2e0f0

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_FormalSeries_coeff_single_subst
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.DepthLeContent
noncomputable section
namespace GlobalTheory.FGDepth.DepthLeContent
theorem _root_.solution {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
    (G : LogFGL v d) {ex : Fin d → MvPowerSeries (Fin d) C} (h : IsExp G ex) (a b : Fin d) :
    coeff (Finsupp.single b 1) (ex a) = if a = b then 1 else 0 := by
  have e := congrArg (coeff (Finsupp.single b 1)) (h.2 a)
  rw [GlobalTheory.FormalSeries.coeff_single_subst h.1] at e
  simp only [G.lg_lin, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, coeff_X] at e
  rw [e]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Finsupp.single_left_inj one_ne_zero, Ne.symm hab]
end GlobalTheory.FGDepth.DepthLeContent
