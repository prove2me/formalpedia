-- Prove2me | solution 1 for GlobalTheory.HeightTwo.weierstrassP_nat_mul_product_series_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:48:36.647036+00:00
-- url     : https://prove2.me/submissions/104b7c24-ee64-4c9d-96b7-7c97c6b82259

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Definitions.hex_1d.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_USideB
import Definitions.hex_df.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLeStatement
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProductStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReductionStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormWeierstrassPSubEqOneOfGood
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReduction
import Theorems.hex_97.hex_58.Thm_GlobalTheory_HeightTwo_analyticAt_shiftFn
import Theorems.hex_93.hex_bd.Thm_GlobalTheory_HeightTwo_taylor0_shiftFn
import Theorems.hex_2e.hex_c2.Thm_GlobalTheory_HeightTwo_shiftFn_eq
import Theorems.hex_60.hex_08.Thm_GlobalTheory_HeightTwo_taylor0_prod_shiftFn
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_06.hex_cc.Thm_Formalism_L2_Th1_F_Taylor_taylor0_congr
import Theorems.hex_62.hex_32.Thm_Formalism_L2_Th1_F_Taylor_taylor0_mul
import Theorems.hex_f7.hex_aa.Thm_Formalism_L2_Th1_F_Taylor_taylor0_rescale
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HeightTwo
open Formalism.L2.Th1.F Formalism.L2.Th1.F.Taylor Formalism.L2.Th1.C Formalism.L2.Th1.C.USideB Formalism.L2.Th1.C.WeierstrassCurveSeries
namespace GlobalTheory.HeightTwo
theorem _root_.solution (L : PeriodPair) (n e : ℂ) (hn : n ≠ 0) (S : Finset ℂ) (a b : ℂ → ℂ)
    (h : ∀ z, n * z ∉ L.lattice →
      n ^ 2 * (L.weierstrassP (n * z) - e) * ∏ P ∈ S, (L.weierstrassP z - a P) =
        (L.weierstrassP z - e) * ∏ P ∈ S, (L.weierstrassP z - b P)) :
    rescale n (wpShift (pSeries L) e) * ∏ P ∈ S, wpShift (pSeries L) (a P) =
      wpShift (pSeries L) e * ∏ P ∈ S, wpShift (pSeries L) (b P) := by
  have hc : Filter.Tendsto (fun z : ℂ => n * z) (nhds 0) (nhds 0) := by
    have : Continuous fun z : ℂ => n * z := by fun_prop
    simpa using this.tendsto 0
  have ha : AnalyticAt ℂ (fun z => shiftFn L e (n * z)) 0 :=
    AnalyticAt.comp_of_eq (g := shiftFn L e) (f := fun z : ℂ => n * z) (analyticAt_shiftFn L e) (by fun_prop) (by simp)
  rw [← (taylor0_prod_shiftFn L S a).2, ← (taylor0_prod_shiftFn L S b).2, ← taylor0_shiftFn,
    ← taylor0_rescale n (analyticAt_shiftFn L e), ← taylor0_mul ha (taylor0_prod_shiftFn L S a).1,
    ← taylor0_mul (analyticAt_shiftFn L e) (taylor0_prod_shiftFn L S b).1]
  apply taylor0_congr
  filter_upwards [hc.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz
  by_cases h0 : z = 0
  · simp [h0, shiftFn]
  have hnz : n * z ≠ 0 := mul_ne_zero hn h0
  have h1 : n * z ∉ L.lattice := fun hm => hz ⟨hm, hnz⟩
  simp only [shiftFn_eq L _ _ h0, shiftFn_eq L _ _ hnz, Finset.prod_mul_distrib]
  linear_combination (z ^ 2 * ∏ P ∈ S, z ^ 2) * h z h1
end GlobalTheory.HeightTwo
