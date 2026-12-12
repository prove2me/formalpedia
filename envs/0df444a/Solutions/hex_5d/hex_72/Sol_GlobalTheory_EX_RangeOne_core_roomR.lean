-- Prove2me | solution 1 for GlobalTheory.EX.RangeOne.core_roomR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:56.473232+00:00
-- url     : https://prove2.me/submissions/638394f8-4bfd-4189-9b05-c195b0837e58

import Mathlib
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Definitions.hex_64.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_WittIdentPI
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_d0.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KapCore
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_d3.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankOnDigitsCast
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Definitions.hex_0a.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_StWeyl
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Definitions.hex_30.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_AiAddMulLeA0
import Definitions.hex_81.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockFG
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
import Definitions.hex_14.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WittPNe
import Definitions.hex_0a.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinalTheorems
import Definitions.hex_80.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_DualFlatOf
import Definitions.hex_ac.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_DualLat
import Definitions.hex_e8.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PosCoreLetter
import Definitions.hex_e8.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SettingCharZeroAt
import Definitions.hex_7f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SettingCZ
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Definitions.hex_fe.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_GTheta
import Definitions.hex_15.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OPlusAtOf
import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_41.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFFinal
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorOfPairLift
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.RangeOne
open Formalism.MainNotions.G Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
namespace GlobalTheory.EX.RangeOne
theorem _root_.solution {b' g A P Q k c de be eps N Y N1 ka : ℝ} (hb : 0 < b') (hAP : g - k * P < A * P)
    (hbT : b' * (1 - be) ≤ g) (hbe : be ≤ de / 2 - 18 * eps) (heps : 0 ≤ eps) (hde6 : de < 1 / 6)
    (hde40 : 40 * eps ≤ de) (hepsk : 1 / k ≤ eps) (hk5 : 5 ≤ k) (hQ1 : 1 ≤ Q) (hP0 : 0 < P) (hPQ : P ≤ Q)
    (sq_level_le_degree : 2 * N1 + 3 ≤ k) (hN2 : 2 ≤ N) (hY1 : 1 ≤ Y) (hHc : 1 * k ^ 3 * N * Q ^ 4 * c * Y ≤ b')
    (hc1 : 1 ≤ c) (hA0 : 0 ≤ A) (hN10 : 0 ≤ N1) (hka : ka = 13 * k * N1 * Q) :
    c * (ka + 2 * Q + 3 * k) + 4 ≤ de / 4 * A := by
  have hk0 : 0 < k := by linarith
  have hQ0 : 0 < Q := by linarith
  have hbe12 : be ≤ 1 / 12 := by linarith
  have h1 : b' * (11 / 12) ≤ b' * (1 - be) := mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h2 : A * P ≤ A * Q := mul_le_mul_of_nonneg_left hPQ hA0
  have h3 : k * P ≤ k * Q := mul_le_mul_of_nonneg_left hPQ hk0.le
  have hAQ : b' * (11 / 12) - k * Q ≤ A * Q := by linarith
  have hQ2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hk3 : 0 ≤ k ^ 3 := by positivity
  have hb2 : 2 * k ^ 3 * Q ^ 2 * c ≤ b' := by
    have a0 : 0 ≤ k ^ 3 * c := by positivity
    have a1 : 2 * k ^ 3 * Q ^ 2 * c ≤ 2 * k ^ 3 * Q ^ 4 * c := by
      have := mul_le_mul_of_nonneg_left hQ2 a0
      linarith
    have a5 : 0 ≤ k ^ 3 * Q ^ 4 * c := by positivity
    have a2 : 2 * (k ^ 3 * Q ^ 4 * c) ≤ N * (k ^ 3 * Q ^ 4 * c) := mul_le_mul_of_nonneg_right hN2 a5
    have a6 : 0 ≤ N * (k ^ 3 * Q ^ 4 * c) := by positivity
    have a3 : N * (k ^ 3 * Q ^ 4 * c) * 1 ≤ N * (k ^ 3 * Q ^ 4 * c) * Y := mul_le_mul_of_nonneg_left hY1 a6
    have a4 : 1 * k ^ 3 * N * Q ^ 4 * c * Y = N * (k ^ 3 * Q ^ 4 * c) * Y := by ring
    linarith
  have hA1 : ((11 / 6) * k ^ 3 * Q * c - k) * Q ≤ A * Q := by
    have e : ((11 / 6) * k ^ 3 * Q * c - k) * Q = (11 / 12) * (2 * k ^ 3 * Q ^ 2 * c) - k * Q := by ring
    rw [e]
    linarith
  have hA2 : (11 / 6) * k ^ 3 * Q * c - k ≤ A := le_of_mul_le_mul_right hA1 hQ0
  have hdek : 40 ≤ de * k := by
    have a1 : 40 * (1 / k) ≤ de := by linarith
    have a2 : 40 * (1 / k) * k = 40 := by field_simp
    have a3 : 40 * (1 / k) * k ≤ de * k := mul_le_mul_of_nonneg_right a1 hk0.le
    linarith
  have hfin : ((55 / 3) * k ^ 2 * Q * c - 10) * k ≤ de / 4 * A * k := by
    have a1 : 40 * A ≤ de * k * A := mul_le_mul_of_nonneg_right hdek hA0
    have a2 : ((55 / 3) * k ^ 2 * Q * c - 10) * k = (10 / 1) * ((11 / 6) * k ^ 3 * Q * c - k) := by ring
    have a3 : de / 4 * A * k = (de * k * A) / 4 := by ring
    rw [a2, a3]
    linarith
  have hfin2 : (55 / 3) * k ^ 2 * Q * c - 10 ≤ de / 4 * A := le_of_mul_le_mul_right hfin hk0
  have hN1 : N1 ≤ k := by linarith
  have hkaB : ka ≤ 13 * k ^ 2 * Q := by
    rw [hka]
    have a1 : k * N1 ≤ k * k := mul_le_mul_of_nonneg_left hN1 hk0.le
    have a2 : k * N1 * Q ≤ k * k * Q := mul_le_mul_of_nonneg_right a1 hQ0.le
    have e1 : 13 * k * N1 * Q = 13 * (k * N1 * Q) := by ring
    have e2 : 13 * k ^ 2 * Q = 13 * (k * k * Q) := by ring
    rw [e1, e2]
    linarith
  have hkQ : k ≤ k * Q := le_mul_of_one_le_right hk0.le hQ1
  have hk25 : 5 * 5 ≤ k * k := mul_le_mul hk5 hk5 (by norm_num) hk0.le
  have hk5k : 5 * k ≤ k * k := mul_le_mul_of_nonneg_right hk5 hk0.le
  have hc0 : 0 ≤ c := by linarith
  have hQc0 : 0 ≤ Q * c := mul_nonneg hQ0.le hc0
  have hQc1 : 1 ≤ Q * c := one_le_mul_of_one_le_of_one_le hQ1 hc1
  have hQc : 25 * (Q * c) ≤ k * k * (Q * c) := by
    have := mul_le_mul_of_nonneg_right hk25 hQc0
    linarith
  have hkQc : 5 * k * (Q * c) ≤ k * k * (Q * c) := mul_le_mul_of_nonneg_right hk5k hQc0
  have hX : k ^ 2 * Q * c = k * k * (Q * c) := by ring
  have hfirst : c * (ka + 2 * Q + 3 * k) ≤ c * (13 * k ^ 2 * Q + 2 * Q + 3 * (k * Q)) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    linarith
  have e1 : c * (13 * k ^ 2 * Q + 2 * Q + 3 * (k * Q)) =
      13 * (k * k * (Q * c)) + 2 * (Q * c) + 3 * (k * (Q * c)) := by ring
  have e2 : 55 / 3 * k ^ 2 * Q * c = 55 / 3 * (k * k * (Q * c)) := by ring
  have e3 : 5 * k * (Q * c) = 5 * (k * (Q * c)) := by ring
  rw [e1] at hfirst
  rw [e2] at hfin2
  rw [e3] at hkQc
  linarith
end GlobalTheory.EX.RangeOne
