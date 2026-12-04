-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mem_KDq_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:48:38.54981+00:00
-- url     : https://prove2.me/submissions/084f2a3f-4b6a-45c3-9ddb-90d66c0e8ab7

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Theorems.hex_2d.hex_d2.Thm_GlobalTheory_Mem_Col2_val_eq_one_of_sub
import Theorems.hex_0d.hex_58.Thm_GlobalTheory_Mem_Col2_val_mul_sub_one_lt
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_Mem_Col2_adAt_finAf
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap
import Theorems.hex_9e.hex_c1.Thm_GlobalTheory_Mem_Col2_sigR_inclE
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR
import Theorems.hex_31.hex_e6.Thm_GlobalTheory_Mem_Col2_exists_real_approx
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_43.hex_5f.Thm_GlobalTheory_Mem_Col2_mem_KDq_of_local
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_fa.hex_7a.Thm_GlobalTheory_Mem_DetClass_div_sub_one_lt
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF OverP)
open Formalism.HermitianLatticesTheory (localization₂ gmap)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory.TopStep (IsLiftFr)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SG SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
variable {H SG SQ}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (h : LevOk H SG SQ) (b : Ideles H.E)
    (h1 : ∀ w, Valued.v (compAt w b) = Valued.v (compAt (conjPrime₂ w) b))
    (h2 : ∀ P ∈ uSG SG SQ, Valued.v (compAt P b /
      adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E b : AfE H.F H.E)) - 1) < 1) : b ∈ KDq H SQ := by
  refine mem_KDq_of_local H SQ b fun v => ?_
  have hb0 : ∀ w, compAt w b ≠ 0 := fun w => ((Group.isUnit b).map (compAt w)).ne_zero
  by_cases hv : ∃ P ∈ uSG SG SQ, P.under (𝓞 H.F) = v
  · obtain ⟨P, hP, rfl⟩ := hv
    have hne : conjPrime₂ (conjPrime₂ P) ≠ conjPrime₂ P := by
      rw [CharValCompare.conjP_conjP]
      exact fun e => h.split P hP (e ▸ hP)
    obtain ⟨k, hk⟩ := exists_real_approx (host_cmData R H) hne ((Group.isUnit b).map (compAt (conjPrime₂ P))).unit
    rw [IsUnit.unit_spec] at hk
    have k1 := (DetClass.div_sub_one_lt _ hk).2
    have e1 := valued_sigR (host_cmData R H) P (finAf H.F H.E b : AfE H.F H.E)
    have e2 := valued_sigR (host_cmData R H) P ((finAf H.F H.E b : AfE H.F H.E) -
      Formalism.UG.inclE (F := H.F) (FiniteAdeleRing (𝓞 H.F) H.F) (algebraMap H.F H.E k))
    rw [map_sub (Formalism.UG.sigR _ _), map_sub (adAt _ _), map_sub (adAt _ _), sigR_inclE,
      ((host_cmData R H).fixed _).2 ⟨_, rfl⟩, adAt_inclE, adAt_inclE, adAt_finAf] at e2
    rw [adAt_finAf] at e1
    rw [← e1, ← e2] at hk
    have k2 := (DetClass.div_sub_one_lt _ hk).2
    have hs0 : adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E b : AfE H.F H.E)) ≠ 0 := by
      rw [← (Valued.v : Valuation (P.adicCompletion H.E) _).ne_zero_iff, e1, Valuation.ne_zero_iff]
      exact hb0 _
    have k3 : Valued.v (compAt P b / algebraMap H.E _ (algebraMap H.F H.E k) - 1) < 1 := by
      rw [← div_mul_div_cancel₀ hs0]
      exact val_mul_sub_one_lt _ (h2 P hP) k2
    refine ⟨k, fun w hw => ?_⟩
    rcases (under_eq_iff H P w).1 hw with rfl | rfl
    · exact ⟨val_eq_one_of_sub _ k3, fun _ => k3⟩
    · exact ⟨val_eq_one_of_sub _ k1, fun _ => k1⟩
  · by_cases hv' : ∃ P : HeightOneSpectrum (𝓞 H.E), P.under (𝓞 H.F) = v
    · obtain ⟨P, rfl⟩ := hv'
      obtain ⟨-, -, -, hun, -⟩ := HostCM.host_cm R H
      refine ⟨unif (P.under (𝓞 H.F)) ^ (-WithZero.log (Valued.v (compAt P b))), fun w hw => ⟨?_, fun hl => ?_⟩⟩
      · have e1 : Valued.v (compAt w b) = Valued.v (compAt P b) := by
          rcases (under_eq_iff H P w).1 hw with rfl | rfl
          · rfl
          · exact (h1 P).symm
        have e2 := hun w (unif (P.under (𝓞 H.F)))
        rw [hw, ordF_unif_self] at e2
        have e3 : w.valuation H.E (algebraMap H.F H.E (unif (P.under (𝓞 H.F)) : (H.F)ˣ)) = WithZero.exp (-1 : ℤ) := by
          rw [← e2]
          unfold ordF
          rw [neg_neg, WithZero.exp_log (by simp)]
          rfl
        rw [map_div₀, valued_algebraMap, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, e3, e1, ← WithZero.exp_zsmul]
        simp only [smul_eq_mul, mul_neg, mul_one, neg_neg]
        rw [WithZero.exp_log ((Valuation.ne_zero_iff _).2 (hb0 P)), div_self ((Valuation.ne_zero_iff _).2 (hb0 P))]
      · refine absurd ?_ hv
        rcases h.level hl with h' | h'
        · exact ⟨w, h', hw⟩
        · exact ⟨_, h', ((under_eq_iff H w _).2 (Or.inr rfl)).trans hw⟩
    · exact ⟨1, fun w hw => absurd ⟨w, hw⟩ hv'⟩
end GlobalTheory.Mem.Col2
