-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.derivAt0_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:19.58605+00:00
-- url     : https://prove2.me/submissions/7f3e4a41-8973-42a7-8307-9f7d11c5033e

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_c9.hex_31.Thm_P2M_GlobalTheory_FGDepth_DepthAdd_mfact_zero__ff177e7cb463
import Theorems.hex_ec.hex_8e.Thm_GlobalTheory_FGDepth_DepthAdd_derivAt0_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution (g : MvPowerSeries σ C) :
    derivAt0 (1 : MvPolynomial σ C) g = constantCoeff g := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, derivAt0_monomial,
    mfact_zero', coeff_zero_eq_constantCoeff_apply, one_mul, one_mul]
end GlobalTheory.FGDepth.DepthAdd
