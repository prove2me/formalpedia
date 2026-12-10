-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierXAll.lenI_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:10.559946+00:00
-- url     : https://prove2.me/submissions/f08aad0a-d4d5-474b-9dd5-69da1fb789ac

import Mathlib
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_92.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierDataBuiltOfCompactTest
import Definitions.hex_1a.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTParNums
import Definitions.hex_dd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypes
import Definitions.hex_c7.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GridsRichITc
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
import Definitions.hex_ed.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Definitions.hex_73.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPropGram
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_ab.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypesClosed
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_d4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtPtSome
import Definitions.hex_9b.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtRZero
import Definitions.hex_6c.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtLZero
import Definitions.hex_ea.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WeightDeterminantBlockEq
import Definitions.hex_05.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJoint
import Definitions.hex_77.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJointAt
import Definitions.hex_92.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXCap
import Definitions.hex_e0.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EnergyCompactTestBound
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_55.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsCompact
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_21.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXAll
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierXAll
open Formalism.FourierDecayAlt
namespace Formalism.L2.SG.Pf.CarrierXAll
theorem _root_.solution (CDel Cb Cq : ℝ) (hCDel : 4 < CDel) (hCb : 0 < Cb) :
    ∃ k0 : ℕ, ∀ {ι : Type} [Fintype ι] (G : Sz.Glob ι) (bb : ℝ), k0 ≤ G.k → G.Hyp bb CDel Cb →
      Cq * ((G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 + ((G.r : ℝ) + 1) ^ 4) ≤ G.lenI := by
  set M0 : ℝ := 4 * |Cq| + 5 with hM0
  refine ⟨⌈Real.exp (M0 / Cb)⌉₊ + 2, ?_⟩
  intro ι _ G bb hk hH
  have hm : G.m = 2 * G.r + 2 := rfl
  have hfm : G.m ≤ G.f := hH.hmf
  have hf2 : 2 ≤ G.f := by omega
  have hne : Nonempty ι := by
    have : 0 < Fintype.card ι := by
      have : G.f = Fintype.card ι := rfl
      omega
    exact Fintype.card_pos_iff.mp this
  obtain ⟨w⟩ := hne
  have hbb1 : 1 < bb := hH.hbb
  have hk2 : 2 ≤ G.k := by omega
  have hkR : (2 : ℝ) ≤ (G.k : ℝ) := by exact_mod_cast hk2
  have hkpos : (0 : ℝ) < (G.k : ℝ) := by linarith

  have hkexp : Real.exp (M0 / Cb) ≤ (G.k : ℝ) := by
    have h1 : Real.exp (M0 / Cb) ≤ (⌈Real.exp (M0 / Cb)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (M0 / Cb)⌉₊ : ℕ) : ℝ) ≤ (G.k : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (M0 / Cb)⌉₊ ≤ G.k)
    linarith
  have hlogk : M0 / Cb ≤ Real.log (G.k : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log hkpos]; exact hkexp
  have hCblog : M0 ≤ Cb * Real.log (G.k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogk hCb.le
    rwa [mul_div_cancel₀ _ hCb.ne'] at this

  have hb1 : (G.k : ℝ) ^ Cb ≤ G.b w 1 := hH.hnode w 1 le_rfl (by omega)
  have hb2 : G.b w 1 ≤ bb ^ 2 := (hH.hsmall w).hbj 1 le_rfl (by show 1 ≤ 2 * G.r + 2; omega)
  have hkb : (G.k : ℝ) ^ Cb ≤ bb ^ 2 := hb1.trans hb2
  have hlog : Cb * Real.log (G.k : ℝ) ≤ 2 * Real.log bb := by
    have hp : (0 : ℝ) < (G.k : ℝ) ^ Cb := Real.rpow_pos_of_pos hkpos _
    have := Real.log_le_log hp hkb
    rwa [Real.log_rpow hkpos, Real.log_pow, Nat.cast_ofNat] at this
  have hLb : M0 / 2 ≤ Real.log bb := by linarith

  set X : ℝ := (G.k : ℝ) * ((G.r : ℝ) + 1) with hX
  have hr0 : (0 : ℝ) ≤ (G.r : ℝ) := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (G.r : ℝ) + 1 := by linarith
    nlinarith
  have hfR : 2 * (G.r : ℝ) + 2 ≤ (G.f : ℝ) := by
    have : 2 * G.r + 2 ≤ G.f := by omega
    exact_mod_cast this
  have hM05 : 5 ≤ M0 := by rw [hM0]; have := abs_nonneg Cq; linarith
  have hbase : X * M0 ≤ (G.k : ℝ) * G.f * Real.log bb := by
    have e1 : X * M0 = (G.k : ℝ) * (2 * ((G.r : ℝ) + 1)) * (M0 / 2) := by rw [hX]; ring
    rw [e1]
    apply mul_le_mul _ hLb (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hkpos.le
  set base : ℝ := (G.k : ℝ) * G.f * Real.log bb with hbdef
  have hbase1 : 1 ≤ base := by nlinarith
  have hDel : base ^ CDel ≤ G.Del := hH.hDel
  have h4 : base ^ (4 : ℕ) ≤ base ^ CDel := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase1 (by norm_num; linarith)
  have hXM : (X * M0) ^ 4 ≤ base ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
  have hXM' : X ^ 4 * M0 ≤ (X * M0) ^ 4 := by
    have : M0 ≤ M0 ^ 4 := by
      have : (1 : ℝ) ≤ M0 := by linarith
      calc M0 = M0 ^ 1 := (pow_one _).symm
        _ ≤ M0 ^ 4 := pow_le_pow_right₀ this (by norm_num)
    calc X ^ 4 * M0 ≤ X ^ 4 * M0 ^ 4 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (X * M0) ^ 4 := by ring
  have hDX : X ^ 4 * M0 ≤ G.Del := by linarith

  have hp1 : (G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 ≤ X ^ 4 := by
    have hr1 : (1 : ℝ) ≤ (G.r : ℝ) + 1 := by linarith
    have a : (G.k : ℝ) ≤ (G.k : ℝ) ^ 4 := by
      calc (G.k : ℝ) = (G.k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (G.k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have b : ((G.r : ℝ) + 1) ^ 3 ≤ ((G.r : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [hX, mul_pow]; exact mul_le_mul a b (by positivity) (by positivity)
  have hp2 : ((G.r : ℝ) + 1) ^ 4 ≤ X ^ 4 := by
    have : (G.r : ℝ) + 1 ≤ X := by rw [hX]; nlinarith
    exact pow_le_pow_left₀ (by linarith) this 4
  have hP0 : 0 ≤ (G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 + ((G.r : ℝ) + 1) ^ 4 := by positivity
  have hCq : Cq * ((G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 + ((G.r : ℝ) + 1) ^ 4) ≤ |Cq| * (2 * X ^ 4) := by
    calc Cq * ((G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 + ((G.r : ℝ) + 1) ^ 4)
        ≤ |Cq| * ((G.k : ℝ) * ((G.r : ℝ) + 1) ^ 3 + ((G.r : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hP0
      _ ≤ |Cq| * (2 * X ^ 4) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hX4 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  unfold Sz.Glob.lenI
  have : |Cq| * (2 * X ^ 4) ≤ G.Del / 2 - 5 / 2 := by
    have e : X ^ 4 * M0 = 4 * |Cq| * X ^ 4 + 5 * X ^ 4 := by rw [hM0]; ring
    nlinarith [abs_nonneg Cq]
  linarith
end Formalism.L2.SG.Pf.CarrierXAll
