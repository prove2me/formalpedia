-- Prove2me | solution 2 for GlobalTheory.CovTop.WtRun.numbers
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:34:22.092689+00:00
-- url     : https://prove2.me/submissions/621f2aba-a867-439d-baa6-8949bf6322bd

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_dc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoversOfLifts
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParamCoeffSumLeAtIndex
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_1f.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_numbers
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtRun
theorem _root_.solution {f r Lr PP T Dd c0 kp b : ℝ} (hf : 8 ≤ f) (hr : 2 ≤ r) (hL : 10 ≤ Lr) (hPP : (f * r * Lr) ^ 12 ≤ PP)
    (hT : PP ^ 2 ≤ T) (hDd1 : 1 ≤ Dd) (hDd : Dd ≤ f * r ^ 2) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 22 * f ^ 2 * r ^ 4)
    (hb : b ≤ PP * kp) (hrows : PP * T * Dd ^ 2 * Lr ≤ b) :
    (r + 1) * kp + f * (r * (2 * |c0| + 3 * r + 4 * r * (T + Dd + 1))) ≤ (f * r * Lr) ^ 2 * kp := by
  set X := f * r * Lr with hX
  have hf0 : 0 ≤ f := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hfr : 16 ≤ f * r := by nlinarith
  have hX160 : 160 ≤ X := by rw [hX]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hX3 : f ^ 2 * r ^ 3 ≤ X ^ 3 := by
    have a : f ^ 2 * r ^ 3 ≤ (f * r) ^ 3 := by
      have : f ^ 2 * r ^ 3 * 1 ≤ f ^ 2 * r ^ 3 * f := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have b : (f * r) ^ 3 ≤ X ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hX]; nlinarith
    linarith
  have hX12 : 44 * X ^ 3 ≤ X ^ 12 := by
    have : X ^ 12 = X ^ 3 * X ^ 9 := by ring
    rw [this]
    have : (44:ℝ) ≤ X ^ 9 := by
      have : X ≤ X ^ 9 := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 9 := pow_le_pow_right₀ hX1 (by norm_num)
      linarith
    nlinarith [pow_pos (by linarith : (0:ℝ) < X) 3]
  have hPP1 : 1 ≤ PP := le_trans (one_le_pow₀ hX1) hPP
  have hPPT : PP ≤ T := by nlinarith
  have hT : X ^ 12 ≤ T := le_trans hPP hPPT
  have hT1 : 1 ≤ T := by nlinarith [one_le_pow₀ hX1 (n := 12)]
  have hkp : 10 * T ≤ kp := by
    have h1 : PP * T * Lr ≤ PP * T * Dd ^ 2 * Lr := by
      have : 1 ≤ Dd ^ 2 := one_le_pow₀ hDd1
      have h0 : 0 ≤ PP * T * Lr := by have : 0 ≤ T := by linarith
                                      have : 0 ≤ Lr := by linarith
                                      positivity
      have := mul_le_mul_of_nonneg_left this h0
      calc PP * T * Lr = PP * T * Lr * 1 := (mul_one _).symm
        _ ≤ PP * T * Lr * Dd ^ 2 := this
        _ = PP * T * Dd ^ 2 * Lr := by ring
    have h2 : PP * (T * Lr) ≤ PP * kp := by nlinarith
    have h3 : T * Lr ≤ kp := le_of_mul_le_mul_left h2 (by linarith)
    nlinarith
  have hc0abs : |c0| = c0 := abs_of_nonneg hc0
  rw [hc0abs]
  have hDdT : Dd ≤ T := by
    have : f * r ^ 2 ≤ X ^ 3 := by
      have : f * r ^ 2 ≤ f ^ 2 * r ^ 3 := by
        have : f * r ^ 2 * 1 ≤ f * r ^ 2 * (f * r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      linarith
    nlinarith [pow_pos (by linarith : (0:ℝ) < X) 3]
  have hin : 2 * c0 + 3 * r + 4 * r * (T + Dd + 1) ≤ 14 * r * T := by
    have a : 2 * c0 ≤ r * T := by
      have : 44 * f ^ 2 * r ^ 4 ≤ r * T := by
        have : 44 * (f ^ 2 * r ^ 3) ≤ T := by nlinarith
        nlinarith
      nlinarith
    have b : 3 * r ≤ r * T := by nlinarith
    have c : 4 * r * (T + Dd + 1) ≤ 12 * r * T := by nlinarith
    linarith
  have hsec : f * (r * (2 * c0 + 3 * r + 4 * r * (T + Dd + 1))) ≤ 14 * f * r ^ 2 * T := by
    have := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ f * r)
    nlinarith
  have hsec2 : 14 * f * r ^ 2 * T ≤ 2 * f * r ^ 2 * kp := by
    have : 0 ≤ f * r ^ 2 := by positivity
    nlinarith
  have hkp0 : 0 ≤ kp := by linarith
  have hfin : (r + 1) * kp + 2 * f * r ^ 2 * kp ≤ X ^ 2 * kp := by
    have : r + 1 + 2 * f * r ^ 2 ≤ X ^ 2 := by
      have e : X ^ 2 = (f * r) * (f * r) * Lr ^ 2 := by rw [hX]; ring
      have hL2 : 100 ≤ Lr ^ 2 := by nlinarith
      have hfr2 : 0 ≤ (f * r) * (f * r) := by positivity
      rw [e]; nlinarith
    nlinarith
  linarith
