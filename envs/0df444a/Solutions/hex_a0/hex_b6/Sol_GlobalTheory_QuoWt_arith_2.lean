-- Prove2me | solution 2 for GlobalTheory.QuoWt.arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:21:39.507273+00:00
-- url     : https://prove2.me/submissions/adf733f8-6370-40b7-9e11-c11813b7a8cb

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictAntiOfStep
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHoldsStatement
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedWeightsDominantOfGapsStatement
import Definitions.hex_51.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarGapParameterInequalityStatement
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
import Definitions.hex_15.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParameterStrictAntitone
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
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
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith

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
open GlobalTheory GlobalTheory.QuoWt
theorem _root_.solution : ∀ (T D c0 h0 N f m k PP : ℝ), 4 * D + 4 ≤ T → 4 * T ^ 2 ≤ h0 → PP * T * N * f ^ 2 * m ^ 2 * k * D ≤ h0 →
    4 * (c0 + 2 * N + T + D + 1) ≤ h0 → 0 ≤ c0 → c0 ≤ 22 * f ^ 2 * N ^ 4 → D = f * (N * (N - 1) / 2) → 40 ≤ PP →
    N + 4 ≤ 2 * k → 2 ≤ m → 6 ≤ N → 8 ≤ f →
    (T + c0) * (T + D + 1) + c0 + 2 * N - 2 ≤ h0 ∧ 2 * N + D ≤ T := by
  intro T D c0 h0 N f m k PP hT hh0 hP hc hc0 hc0' hD hPP hk hm hN hf
  have hNN : N * (N - 1) / 2 ≥ 15 := by nlinarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hT0 : 0 ≤ T := by linarith
  have hDN : D ≥ 10 / 3 * N ^ 2 := by
    rw [hD]
    have h1 : N * (N - 1) / 2 ≥ 5 / 12 * N ^ 2 := by nlinarith
    nlinarith
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hk2 : N / 2 ≤ k := by linarith
  have hA : 80 * N ≤ PP * m ^ 2 * k := by
    calc 80 * N = 40 * 4 * (N / 2) := by ring
      _ ≤ PP * m ^ 2 * k := by
        apply mul_le_mul (mul_le_mul hPP hm2 (by norm_num) (by linarith)) hk2 (by linarith) (by positivity)
  have hY0 : 0 ≤ T * N * f ^ 2 * D := by
    have : 0 ≤ N := by linarith
    positivity
  have hB : 80 * N * (T * N * f ^ 2 * D) ≤ h0 := by
    calc 80 * N * (T * N * f ^ 2 * D) ≤ PP * m ^ 2 * k * (T * N * f ^ 2 * D) :=
          mul_le_mul_of_nonneg_right hA hY0
      _ = PP * T * N * f ^ 2 * m ^ 2 * k * D := by ring
      _ ≤ h0 := hP
  have hTNf : 0 ≤ T * N * f ^ 2 * N := by
    have : 0 ≤ N := by linarith
    positivity
  have hC : T * N * f ^ 2 * N * (10 / 3 * N ^ 2) ≤ T * N * f ^ 2 * N * D :=
    mul_le_mul_of_nonneg_left hDN hTNf
  have hZ0 : 0 ≤ f ^ 2 * N ^ 4 * T := by positivity
  have hcT : c0 * T ≤ 22 * f ^ 2 * N ^ 4 * T := mul_le_mul_of_nonneg_right hc0' hT0
  have hkey : 12 * (c0 * T) ≤ h0 := by
    have e1 : 80 * N * (T * N * f ^ 2 * D) = 80 * (T * N * f ^ 2 * N * D) := by ring
    have e2 : T * N * f ^ 2 * N * (10 / 3 * N ^ 2) = f ^ 2 * N ^ 4 * T * (10 / 3) := by ring
    nlinarith
  have hD1 : D + 1 ≤ T / 4 := by linarith
  have h1 : T * (D + 1) ≤ T * (T / 4) := mul_le_mul_of_nonneg_left hD1 hT0
  have h2 : c0 * (D + 1) ≤ c0 * (T / 4) := mul_le_mul_of_nonneg_left hD1 hc0
  constructor
  · nlinarith
  · nlinarith
