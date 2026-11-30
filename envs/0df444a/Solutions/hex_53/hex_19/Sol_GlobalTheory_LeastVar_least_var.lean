-- Prove2me | solution 1 for GlobalTheory.LeastVar.least_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:51:02.896647+00:00
-- url     : https://prove2.me/submissions/dd69e0a3-f4ec-470b-87f7-c7b10d8c6f26

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Theorems.hex_9f.hex_0e.Thm_GlobalTheory_LeastVar_opNormAt_id
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_08.hex_4e.Thm_Formalism_HN_slopeIneqMean
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_54.hex_87.Thm_GlobalTheory_T_autPointLatticeIntersection_selfDual_properties
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_T_autPointMajorantFrames_give_majorants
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
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar
namespace GlobalTheory.LeastVar
theorem _root_.solution (I : AutInst) (hn : 1 ≤ I.n) (x k : I.GA) (hk : k.2 ∈ I.Kset) :
    least I x * Real.exp (-((∑ v, dOp (uMat (k.1 v))) / I.f)) ≤ least I (x * k) := by
  have h31x := GlobalTheory.T.autPointMajorantFrames_give_majorants I x
  have h31k := GlobalTheory.T.autPointMajorantFrames_give_majorants I (x * k)
  have h30 := GlobalTheory.T.autPointLatticeIntersection_selfDual_properties I x
  have : IsTotallyComplex I.E := h31x.1
  have hnPl : nPl I.E = I.f := h31x.2.1
  have hbij := h31x.2.2.2.1
  have hLk : lamX I (x * k) = lamX I x := h30.2.2.2.2 k hk
  have hfg : (lamX I x).FG := h30.2.1
  have hspan : Submodule.span I.E (lamX I x : Set (Fin I.n → I.E)) = ⊤ := h30.2.2.1
  have hne : lamX I x ≠ ⊥ := by
    intro h
    rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
    have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
    exact bot_ne_top hspan
  have hux : ∀ w, IsUnit (frm I x w).det := fun w => (h31x.2.2.2.2 w).1
  have huk : ∀ w, IsUnit (frm I (x * k) w).det := fun w => (h31k.2.2.2.2 w).1
  have hmap : (lamX I x).map
      ((LinearMap.id : (Fin I.n → I.E) →ₗ[I.E] (Fin I.n → I.E)).restrictScalars (𝓞 I.E)) =
        lamX I x := by
    ext y
    simp
  have hS := slopeIneqMean I.E (Fin I.n → I.E) (Fin I.n) (Fin I.n → I.E) (Fin I.n) (bas I)
    (frm I (x * k)) (bas I) (frm I x) huk hux LinearMap.id (lamX I x) hfg (by rw [hmap]; exact hne)
  have h2 := (hS.2 (lamX I x) hfg hmap.le).2 (fun a _ b _ h => h)
  have hSMx := sizeMu I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) hux (lamX I x) hfg hne
  have hSMk := sizeMu I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I (x * k)) huk (lamX I x) hfg hne
  dsimp only at hSMx hSMk
  have hd : ∀ g : Matrix (Fin I.n) (Fin I.n) ℂ, dOp g = Real.log (opN g) := fun g => rfl
  have hs : ∑ w : InfinitePlace I.E, dOp (uMat (k.1 (w.comap (algebraMap I.F I.E)))) =
      ∑ v, dOp (uMat (k.1 v)) := hbij.sum_comp (fun v => dOp (uMat (k.1 v)))
  have hH : htMap (bas I) (frm I (x * k)) (bas I) (frm I x) LinearMap.id =
      2 * ((∑ v, dOp (uMat (k.1 v))) / I.f) := by
    unfold Formalism.HN.htMap
    rw [hnPl]
    have hw : ∀ w : InfinitePlace I.E,
        Real.log (opNormAt (bas I) (frm I (x * k)) (bas I) (frm I x) w LinearMap.id ^ 2) =
          2 * dOp (uMat (k.1 (w.comap (algebraMap I.F I.E)))) := by
      intro w
      rw [opNormAt_id, Real.log_pow, hd]
      all_goals norm_num
    simp only [hw]
    rw [← Finset.mul_sum, hs]
    ring
  have hlx : least I x = leastSize (bas I) (frm I x) (lamX I x) := rfl
  have hlk : least I (x * k) = leastSize (bas I) (frm I (x * k)) (lamX I x) := by
    rw [← hLk]
    rfl
  rw [hlx, hlk, hSMx.2.2.2.1, hSMk.2.2.2.1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold Formalism.HN.muMaxDef at h2
  rw [hH] at h2
  linarith
end GlobalTheory.LeastVar
