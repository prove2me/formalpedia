-- Prove2me | solution 1 for GlobalTheory.OddBlock.ExpShift.pair_eq_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:33.858799+00:00
-- url     : https://prove2.me/submissions/60c06230-d460-4fe2-b05c-fecb2c75b842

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
import Theorems.hex_59.hex_08.Thm_GlobalTheory_OddBlock_ExpShift_pair_mul_X
import Theorems.hex_d7.hex_3d.Thm_GlobalTheory_OddBlock_ExpShift_pair_rename_inl
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_OddBlock_ExpShift_mixed_add_right
import Theorems.hex_19.hex_c0.Thm_GlobalTheory_OddBlock_ExpShift_mixed_mul_X_inr
import Theorems.hex_a3.hex_a4.Thm_GlobalTheory_OddBlock_ExpShift_mixed_mul_rename_inl
import Theorems.hex_8e.hex_b6.Thm_GlobalTheory_OddBlock_ExpShift_mixed_one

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
theorem _root_.solution (ζ : κ' → MvPolynomial κ C) (F : MvPolynomial κ C)
    (E : MvPowerSeries (κ ⊕ κ') C) (h0 : ∀ g, slice 0 (E * g) = slice 0 g)
    (hd : ∀ j, MvPowerSeries.pderiv C (Sum.inr j) E =
      E * ((MvPolynomial.rename Sum.inl (ζ j) : MvPolynomial (κ ⊕ κ') C) : MvPowerSeries (κ ⊕ κ') C))
    (G : MvPolynomial κ' C) : ∀ g : MvPowerSeries (κ ⊕ κ') C,
    pair (MvPolynomial.rename Sum.inl F * MvPolynomial.rename Sum.inr G) (E * g) =
      mixed F (MvPolynomial.aeval (fun j => (MvPolynomial.rename Sum.inl (ζ j) +
        MvPolynomial.X (Sum.inr j) : MvPolynomial (κ ⊕ κ') C)) G) g := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    intro g
    rw [MvPolynomial.rename_C, mul_comm, MvPolynomial.C_mul', pair, map_smul, ← pair, pair_rename_inl, h0,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mixed, map_smul, ← mixed, mixed_one]
  | add p q hp hq =>
    intro g
    rw [map_add, mul_add, pair, map_add, ← pair, ← pair, hp, hq, map_add, mixed, mixed, mixed, map_add]
  | mul_X p j hp =>
    intro g
    rw [map_mul, MvPolynomial.rename_X, ← mul_assoc, pair_mul_X, Derivation.leibniz, hd, smul_eq_mul,
      smul_eq_mul, mul_comm g, mul_assoc E, ← mul_add, hp, mixed_add_right, map_mul, MvPolynomial.aeval_X,
      mul_add, ← mixed_mul_X_inr, ← mixed_mul_rename_inl, add_comm]
    simp only [mixed, map_add]
end GlobalTheory.OddBlock.ExpShift
