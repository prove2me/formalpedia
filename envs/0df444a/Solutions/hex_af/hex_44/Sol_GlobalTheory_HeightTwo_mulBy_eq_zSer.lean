-- Prove2me | solution 1 for GlobalTheory.HeightTwo.mulBy_eq_zSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:32.884351+00:00
-- url     : https://prove2.me/submissions/586418e7-14bc-4c97-a7dd-5f70cb2d0fb7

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
import Theorems.hex_2f.hex_a6.Thm_Formalism_L2_Th1_A_zSerLog
import Theorems.hex_34.hex_e7.Thm_Formalism_L2_Th1_A_zSerSpec
import Theorems.hex_53.hex_26.Thm_Formalism_L2_Th1_C_USideA_hs_of
import Theorems.hex_43.hex_bb.Thm_Formalism_L2_Th1_C_USideB_hs_of
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HeightTwo
open Formalism.L2.Th1.F Formalism.L2.Th1.F.Taylor Formalism.L2.Th1.C Formalism.L2.Th1.C.USideB Formalism.L2.Th1.C.WeierstrassCurveSeries
namespace GlobalTheory.HeightTwo
theorem _root_.solution {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (n : ℕ) :
    mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) (n : K) = Formalism.L2.Th1.A.zSer W (n : ℤ) := by
  have hL := logPair W
  have h0 := ((Formalism.L2.Th1.A.zSerSpec K W).1 (n : ℤ)).1
  have h1 := Formalism.L2.Th1.A.zSerLog K W (n : ℤ)
  rw [Int.cast_natCast] at h1
  unfold mulBy
  rw [← h1, ← subst_comp_subst_apply (hs_of hL.1) (hs_of h0), hL.2.2.2.1, subst_X (hs_of h0)]
end GlobalTheory.HeightTwo
