-- Prove2me | solution 1 for Formalism.L2.SG.Count.dvi_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:31.29455+00:00
-- url     : https://prove2.me/submissions/80746257-8f24-4025-ac6b-089b96de474f

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_67.hex_c7.Thm_Formalism_L2_SG_Count_dvi_hs_neg
import Theorems.hex_29.hex_a0.Thm_Formalism_L2_SG_Count_dvi_hs_conj
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
open Matrix
namespace Formalism.L2.SG.Count
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (g : Formalism.REAL.UJ ε) (t : ℝ)
    (ht : ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε X ∧
      umat g = k * NormedSpace.exp X ∧ t = Real.sqrt (Formalism.REAL.hs X)) :
    ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε X ∧
      umat g⁻¹ = k * NormedSpace.exp X ∧ t = Real.sqrt (Formalism.REAL.hs X) := by
  obtain ⟨k, X, hK, hX, hgm, ht⟩ := ht
  have hk1 : k ∈ Matrix.unitaryGroup (Fin n) ℂ := hK.1
  have hk : kᴴ * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk1
  have hk2 : k * kᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hk1
  have hJk : k * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * k := hK.2
  have hX1 : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX.1
  have hX2 : X * Formalism.REAL.Jm ε = -(Formalism.REAL.Jm ε * X) := hX.2
  have hY1 : (-X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (-X) = 0 := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hX1, neg_zero]
  have hY2 : (-X) * Formalism.REAL.Jm ε = -(Formalism.REAL.Jm ε * (-X)) := by
    rw [Matrix.neg_mul, hX2, Matrix.mul_neg]
  have hφ : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (k * A * kᴴ) * (k * B * kᴴ) = k * (A * B) * kᴴ := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
  have hJφ : k * Formalism.REAL.Jm ε * kᴴ = Formalism.REAL.Jm ε := by
    rw [hJk, Matrix.mul_assoc, hk2, Matrix.mul_one]
  have hct : (k * (-X) * kᴴ)ᴴ = k * (-X)ᴴ * kᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hK' : kᴴ ∈ Formalism.REAL.Kset ε := by
    show kᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ kᴴ * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * kᴴ
    refine ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact hk
    · calc kᴴ * Formalism.REAL.Jm ε = kᴴ * Formalism.REAL.Jm ε * (k * kᴴ) := by rw [hk2, Matrix.mul_one]
        _ = kᴴ * (Formalism.REAL.Jm ε * k) * kᴴ := by simp only [Matrix.mul_assoc]
        _ = kᴴ * (k * Formalism.REAL.Jm ε) * kᴴ := by rw [hJk]
        _ = Formalism.REAL.Jm ε * kᴴ := by rw [← Matrix.mul_assoc, hk, Matrix.one_mul]
  have hP' : Formalism.REAL.inP ε (k * (-X) * kᴴ) := by
    show ((k * (-X) * kᴴ)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (k * (-X) * kᴴ) = 0) ∧
      (k * (-X) * kᴴ) * Formalism.REAL.Jm ε = -(Formalism.REAL.Jm ε * (k * (-X) * kᴴ))
    constructor
    · rw [hct]
      calc (k * (-X)ᴴ * kᴴ) * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (k * (-X) * kᴴ)
          = (k * (-X)ᴴ * kᴴ) * (k * Formalism.REAL.Jm ε * kᴴ) + (k * Formalism.REAL.Jm ε * kᴴ) * (k * (-X) * kᴴ) := by
            rw [hJφ]
        _ = k * ((-X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * (-X)) * kᴴ := by
            rw [hφ, hφ, Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [hY1, Matrix.mul_zero, Matrix.zero_mul]
    · calc (k * (-X) * kᴴ) * Formalism.REAL.Jm ε = (k * (-X) * kᴴ) * (k * Formalism.REAL.Jm ε * kᴴ) := by rw [hJφ]
        _ = k * ((-X) * Formalism.REAL.Jm ε) * kᴴ := hφ _ _
        _ = k * (-(Formalism.REAL.Jm ε * (-X))) * kᴴ := by rw [hY2]
        _ = -((k * Formalism.REAL.Jm ε * kᴴ) * (k * (-X) * kᴴ)) := by rw [hφ, Matrix.mul_neg, Matrix.neg_mul]
        _ = -(Formalism.REAL.Jm ε * (k * (-X) * kᴴ)) := by rw [hJφ]
  have hE : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  have hku : IsUnit k := ⟨⟨k, kᴴ, hk2, hk⟩, rfl⟩
  have hkinv : k⁻¹ = kᴴ := Matrix.inv_eq_left_inv hk
  have hconj : NormedSpace.exp (k * (-X) * kᴴ) = k * NormedSpace.exp (-X) * kᴴ := by
    rw [← hkinv]
    exact Matrix.exp_conj k (-X) hku
  have hinv : umat g⁻¹ * umat g = 1 := Units.inv_mul (g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  have key : k * NormedSpace.exp X * (NormedSpace.exp (-X) * kᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp X), hE, Matrix.one_mul, hk2]
  refine ⟨kᴴ, k * (-X) * kᴴ, hK', hP', ?_, ?_⟩
  · calc umat g⁻¹ = umat g⁻¹ * (umat g * (NormedSpace.exp (-X) * kᴴ)) := by
          rw [hgm, key, Matrix.mul_one]
      _ = NormedSpace.exp (-X) * kᴴ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = kᴴ * NormedSpace.exp (k * (-X) * kᴴ) := by
          rw [hconj]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
  · rw [ht, dvi_hs_conj k (-X) hk1, dvi_hs_neg]
end Formalism.L2.SG.Count
