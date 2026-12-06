-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DetSpec.mk_eq_detPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:14.542622+00:00
-- url     : https://prove2.me/submissions/39141ed4-a8ab-49b0-88b9-e4cc15ef6bc2

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Theorems.hex_93.hex_50.Thm_GlobalTheory_Mem_Col2_DetSpec_val_det_sub_one_lt
import Theorems.hex_97.hex_a6.Thm_GlobalTheory_Mem_Col2_DetSpec_det_kMat
import Theorems.hex_39.hex_05.Thm_GlobalTheory_Mem_Col2_DetSpec_val_kMat_sub_lt
import Theorems.hex_d1.hex_30.Thm_GlobalTheory_Mem_Col2_DetSpec_compAt_eq
import Theorems.hex_52.hex_2f.Thm_GlobalTheory_Mem_Col2_DetSpec_val_compAt_ne
import Theorems.hex_3a.hex_85.Thm_GlobalTheory_Mem_Col2_DetSpec_val_compAt_eq
import Theorems.hex_b7.hex_82.Thm_GlobalTheory_Mem_Col2_DetSpec_val_compAt_detIdl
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
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_Mem_Col2_adAt_finAf
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_Mem_Col2_extTo_fr
import Theorems.hex_b8.hex_b1.Thm_GlobalTheory_Mem_Col2_mem_KDq_of_conj
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_Mem_Col2_val_inv_sub_one_lt
import Theorems.hex_0d.hex_58.Thm_GlobalTheory_Mem_Col2_val_mul_sub_one_lt
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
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
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution (R : Ranks) (H : Formalism.BasicNotions.Host R) (n : ℕ) (ST SG Q SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
    (p : DecoF H.E n ST SG Q) (g : GL (Fin n) (AfE H.F H.E)) (a : Ideles H.E) (hl : LevOk H SG SQ)
    (hp : IsPtOf (host_cmData R H) g (extTo SQ p)) (ha : IsDetLift (host_cmData R H) g a) :
    (QuotientGroup.mk a : DtQ H SQ) = detPt H SQ p := by
  classical
  have hN : IsSdLat p.deco.1.N := ⟨p.deco.2.lat, p.deco.2.uni⟩
  refine QuotientGroup.eq.2 (mem_KDq_of_conj hl _ (fun w => ?_) fun P hP => ?_)
  · rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv₀, map_inv₀,
      val_compAt_eq ha hN hp.lat (isFr_ptFr p) w, ptIdl, val_compAt_detIdl hl.split hN (isFr_ptFr p) w]
    have : w.valuation H.E (dt (ptFr p w)) ≠ 0 := (Valuation.ne_zero_iff _).2 (CharValCompare.dt_ne _)
    have := val_compAt_ne (conjPrime₂ w) a
    field_simp
  · have k1 : Valued.v ((kMat P g (ptFr p P)).det - 1) < 1 := by
      by_cases h : P ∈ SG
      · exact val_det_sub_one_lt _ (val_kMat_sub_lt hp ⟨P, h⟩ (isLiftFr_ptFr p ⟨P, h⟩))
      · have h' : P ∈ SQ := by simpa [h] using hP
        have e : (adAt H.F P).mapMatrix (g : Matrix (Fin n) (Fin n) (AfE H.F H.E)) =
            (algebraMap H.E (P.adicCompletion H.E)).mapMatrix
              (LinearMap.toMatrix' (ptFr p P : Sp H.E n →ₗ[H.E] Sp H.E n)) := by
          ext1 i j
          refine (hp.fr ⟨P, h'⟩ i j).trans ?_
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix'_apply, extTo_fr]
          congr 2
        have e2 := det_kMat P g (ptFr p P)
        rw [RingHom.map_det, e, ← RingHom.map_det, LinearMap.det_toMatrix', ← CharValCompare.dt_eq,
          mul_right_eq_self₀, map_eq_zero] at e2
        rw [e2.resolve_right (CharValCompare.dt_ne _), sub_self, map_zero]
        exact zero_lt_one
    have k2 : Valued.v (adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E (ptIdl H SQ p) : AfE H.F H.E)) - 1) < 1 := by
      have e := valued_sigR (host_cmData R H) P ((finAf H.F H.E (ptIdl H SQ p) : AfE H.F H.E) - 1)
      rw [map_sub (Formalism.UG.sigR _ _), map_sub (adAt _ _), map_sub (adAt _ _), map_one, map_one, map_one, adAt_finAf] at e
      rw [e, ptIdl, compAt_detIdl _ hN.1, if_neg (hl.split P hP), CharValCompare.conjP_conjP, if_pos hP, sub_self, map_zero]
      exact zero_lt_one
    have e1 : compAt P (ptIdl H SQ p) = algebraMap H.E _ (dt (ptFr p P)) := by
      rw [ptIdl, compAt_detIdl _ hN.1, if_pos hP]
    have e2 := compAt_eq ha P
    have e3 : adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E a : AfE H.F H.E)) *
        adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E (a⁻¹ * ptIdl H SQ p) : AfE H.F H.E)) =
        adAt H.F P (Formalism.UG.sigR (host_cmData R H).sig _ (finAf H.F H.E (ptIdl H SQ p) : AfE H.F H.E)) := by
      rw [← map_mul, ← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    have h0 : compAt P a ≠ 0 := ((Group.isUnit a).map (compAt P)).ne_zero
    have k3 := val_mul_sub_one_lt _ k1 (val_inv_sub_one_lt _ k2)
    rw [e2] at h0
    rw [map_mul (compAt P), map_inv, e1, ← det_kMat P g, e2]
    rw [← e3] at k3
    convert k3 using 3
    have := left_ne_zero_of_mul h0
    field_simp
end GlobalTheory.Mem.Col2.DetSpec
