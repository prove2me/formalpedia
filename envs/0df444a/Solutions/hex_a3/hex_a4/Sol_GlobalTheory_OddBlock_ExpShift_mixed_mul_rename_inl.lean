-- Prove2me | solution 1 for GlobalTheory.OddBlock.ExpShift.mixed_mul_rename_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:06:05.142597+00:00
-- url     : https://prove2.me/submissions/98a2c972-936f-4c3f-a509-f47534a38603

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_7d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreBoundsFactorialMultiIndexCapelliStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetFrobeniusSubPowSupportStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightNonnegExpOfWeightGeInvPrimeSubOneStatement
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorialWeightedPairingDetPowProportionalStatement
import Definitions.hex_a7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DeterminantPairingQuotientValuationLowerBoundStatement
import Definitions.hex_f5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdIccMulFactorial
import Definitions.hex_0d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreAndCapelli
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RadiiValuationDifferences
import Definitions.hex_ce.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NewtonBoundPosAndNewtonStep
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEqStatement
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SumEqOfIsHomogeneous
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_OddBlock_ExpShift_mixed_add_right
import Theorems.hex_f2.hex_01.Thm_GlobalTheory_OddBlock_ExpShift_mixed_smul_right
import Theorems.hex_4c.hex_a7.Thm_GlobalTheory_OddBlock_ExpShift_mixed_mul_X_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.ExpShift
variable {C : Type} [Field C] {κ κ' : Type}
namespace GlobalTheory.OddBlock.ExpShift
theorem _root_.solution (F : MvPolynomial κ C) (p : MvPolynomial κ C) :
    ∀ (H : MvPolynomial (κ ⊕ κ') C) (g : MvPowerSeries (κ ⊕ κ') C),
    mixed F (H * MvPolynomial.rename Sum.inl p) g =
      mixed F H (((MvPolynomial.rename Sum.inl p : MvPolynomial (κ ⊕ κ') C) :
        MvPowerSeries (κ ⊕ κ') C) * g) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro H g
    rw [MvPolynomial.rename_C, MvPolynomial.coe_C, ← MvPowerSeries.smul_eq_C_mul, mixed_smul_right,
      mul_comm H, MvPolynomial.C_mul', mixed, map_smul, smul_eq_mul, mixed]
  | add p q hp hq =>
    intro H g
    rw [map_add, MvPolynomial.coe_add, add_mul, mixed_add_right, ← hp, ← hq, mul_add, mixed, map_add,
      mixed, mixed]
  | mul_X p i hp =>
    intro H g
    rw [map_mul, MvPolynomial.rename_X, ← mul_assoc, mixed_mul_X_inl, hp, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, mul_assoc]
end GlobalTheory.OddBlock.ExpShift
