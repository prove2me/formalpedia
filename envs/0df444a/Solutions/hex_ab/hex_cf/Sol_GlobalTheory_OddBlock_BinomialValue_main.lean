-- Prove2me | solution 1 for GlobalTheory.OddBlock.BinomialValue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:40.127793+00:00
-- url     : https://prove2.me/submissions/5ae72ded-b101-4135-9e4c-65096dd4931e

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
import Theorems.hex_01.hex_78.Thm_GlobalTheory_OddBlock_ExpShift_main
import Theorems.hex_34.hex_58.Thm_GlobalTheory_OddBlock_ExpBinomial_main
import Theorems.hex_dc.hex_a0.Thm_GlobalTheory_OddBlock_expBinomial
import Theorems.hex_6c.hex_48.Thm_GlobalTheory_OddBlock_BinomialValue_expE_cast
import Theorems.hex_dd.hex_c9.Thm_GlobalTheory_OddBlock_BinomialValue_subst_exp
import Theorems.hex_a0.hex_a4.Thm_GlobalTheory_OddBlock_BinomialValue_mfact_cast
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_OddBlock_BinomialValue_detR_eq
import Theorems.hex_9d.hex_d9.Thm_GlobalTheory_OddBlock_BinomialValue_pair_self
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_OddBlock_BinomialValue_hP_eq
import Theorems.hex_f3.hex_33.Thm_GlobalTheory_OddBlock_BinomialValue_constantCoeff_hP
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_OddBlock_BinomialValue_weight_sum
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_OddBlock_BinomialValue_lambdaFactor_zero_eq_one
import Theorems.hex_72.hex_9f.Thm_GlobalTheory_BlockValue_Lead_prod
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_BlockValue_OnlyIn_prod
import Theorems.hex_94.hex_4c.Thm_GlobalTheory_CayleyCapelli_detL_eq
import Theorems.hex_e0.hex_7a.Thm_GlobalTheory_CayleyCapelli_main
import Theorems.hex_84.hex_e2.Thm_GlobalTheory_DetPairingBound_main
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_DetPowPairing_main
import Theorems.hex_b2.hex_26.Thm_GlobalTheory_DiagBlock_main
import Theorems.hex_63.hex_4e.Thm_GlobalTheory_T_determinantPairing_quotient_valuation_lower_bound
import Theorems.hex_7e.hex_ae.Thm_GlobalTheory_T_factorialWeightedPairing_detPow_proportional
import Theorems.hex_40.hex_88.Thm_GlobalTheory_UnitCase_detL_eq
import Theorems.hex_86.hex_02.Thm_GlobalTheory_UnitCase_detR_eq
import Theorems.hex_1d.hex_ab.Thm_GlobalTheory_UnitCase_main
import Theorems.hex_4a.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_subst_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds
noncomputable section
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.BinomialValue
open Formalism.IncomingBounds ReciprocityTheory.PGsh
variable {C : Type} [Field C]
namespace GlobalTheory.OddBlock.BinomialValue
theorem _root_.solution : CoefficientExpansionLambda := by
  intro C _ _ v l hl h5 hv i hi n0 h1 hm1 hm2
  rcases Nat.eq_zero_or_pos n0 with rfl | hn
  · refine ⟨fun s => if s = 0 then 1 else 0, by simp, fun y => ?_, fun s hs => ?_⟩
    · rw [lambdaFactor_zero_eq_one]
      simp [capNat]
    · have : s ≠ 0 := by omega
      simp [this]
  have hl0 : (0 : ℝ) < (l : ℝ) ^ i := by have := hl.pos; positivity
  obtain ⟨Q, hQ0, hQh, hQv, hQ⟩ := GlobalTheory.OddBlock.expBinomial C v l hl hv h5 i (expE l i) n0 hi (expE_cast hl.two_le hi) h1
    (fun α => by
      have h := hm1 α
      rw [weight_sum]
      by_cases ht : v (MvPowerSeries.coeff α h1) = ⊤
      · rw [ht]; exact le_top
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ht
      rw [← hr] at h ⊢
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
      rw [WithTop.coe_le_coe]
      have e1 : r1 l i - del l i = 1 / ((l : ℝ) ^ 2 - 1) + 3 / (8 * (l : ℝ) ^ i) := by
        unfold r1 del rho
        rw [add_sub_assoc]
        congr 1
        field_simp
        ring
      have e2 : r2 l - del l i = 1 / ((l : ℝ) ^ 2 - 1) + 1 / 2 - 1 / (8 * (l : ℝ) ^ i) := rfl
      rw [e1, e2] at h
      linarith)
    (fun α hα => by
      have h := hm2 α hα
      by_contra hc
      push Not at hc
      simp [degR, hc] at h)
  have hcap : ∀ x, (capNat n0 x : C) ≠ 0 := fun x =>
    Nat.cast_ne_zero.2 (GlobalTheory.CayleyCapelli.main.2 C n0 x).2.2.2
  refine ⟨fun s => (∑ A ∈ (cayDet n0 C ^ (l ^ i * s)).support, MvPolynomial.coeff A (cayDet n0 C ^ (l ^ i * s)) *
    (A.prod fun _ e => (e.factorial : C)) * MvPolynomial.coeff A (Q s)) / (capNat n0 (l ^ i * s) : C), ?_, fun y => ?_,
    fun s hs => ?_⟩
  · have := pair_self (C := C) n0 0
    simp only [mul_zero, hQ0]
    rw [pow_zero] at this ⊢
    rw [this, div_self (hcap 0)]
  · have hy := hQ y
    rw [← hP_eq, subst_exp _ (constantCoeff_hP l i n0 h1 hm2), ← GlobalTheory.CayleyCapelli.detL_eq, ← detR_eq] at hy
    rw [LamP, jetAt0]
    simp only [← mfact_cast]
    rw [hy, mul_assoc, Finset.mul_sum _ _ (capNat n0 (l ^ i * y) : C)]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsy : s ≤ y := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have h4 := GlobalTheory.T.factorialWeightedPairing_detPow_proportional C n0 (l ^ i * s) (l ^ i * y) (Q s) (Nat.mul_le_mul_left _ hsy) (hQh s)
    rw [pair_self, pair_self] at h4
    rw [eq_div_of_mul_eq (hcap _) h4]
    ring
  · have := GlobalTheory.T.determinantPairing_quotient_valuation_lower_bound C v l hl hv i n0 s (Q s) hs hn (hQv s hs hn)
    rw [pair_self] at this
    exact this
end GlobalTheory.OddBlock.BinomialValue
