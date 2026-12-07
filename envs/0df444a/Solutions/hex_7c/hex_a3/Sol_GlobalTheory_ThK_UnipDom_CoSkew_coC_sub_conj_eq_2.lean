-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:26:12.650803+00:00
-- url     : https://prove2.me/submissions/20da1889-e8da-438b-9474-ba12bca68a45

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_cA_inclR
import Theorems.hex_e9.hex_49.Thm_GlobalTheory_ThK_UnipDom_CoSkew_conj_conj
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_add_left
import Theorems.hex_26.hex_2b.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sub_left
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_smul_left
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_add_right
import Theorems.hex_38.hex_91.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sub_right
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_smul_right
import Theorems.hex_14.hex_cb.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sum_left
import Theorems.hex_91.hex_ed.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_incV
import Theorems.hex_ae.hex_3a.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_mat
import Theorems.hex_60.hex_84.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_skew
import Theorems.hex_56.hex_b0.Thm_GlobalTheory_ThK_UnipDom_CoSkew_vecMul_incM
import Theorems.hex_b4.hex_73.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_add
import Theorems.hex_09.hex_f3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_smul
import Theorems.hex_91.hex_50.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_mulVec
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_ThK_UnipDom_CoSkew_det_ne_zero
import Theorems.hex_3d.hex_5c.Thm_GlobalTheory_ThK_UnipDom_CoSkew_spans
import Theorems.hex_47.hex_d3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_mem_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
namespace GlobalTheory.ThK.UnipDom.CoSkew
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ g : (Fin d₁ → AE F E) → AE F E, Continuous g ∧
      ∀ u ∈ unip σ W H', coC σ W.J H' u - cA σ (coC σ W.J H' u) = g (coA σ W.J H' u) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ hcm hsk had
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hσ := conj_conj hcm
  have hJ : ∀ i j, σ (W.J i j) = -W.J j i := fun i j => hsk.skew j i
  have hdet := det_ne_zero hsk
  choose zc sc tc hzc using fun i : Fin d => spans hsk had (Pi.single i 1)
  let Pv : (Fin d₁ → AE F E) → Fin d → AE F E := fun a i =>
    ∑ j, inclR (F := F) (AF F) (σ (zc i j)) * cA σ (a j)
  let Wv : (Fin d₁ → AE F E) → Fin d → AE F E := fun a => Pv a ᵥ* incM F W.J⁻¹
  refine ⟨fun a => -fA σ W.J (Wv a) (Wv a), ?_, ?_⟩
  · have hc : Continuous (cA σ : AE F E → AE F E) := IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
    simp only [fA, Wv, Pv, dotProduct, Matrix.mulVec, Matrix.vecMul]
    fun_prop
  · intro u hu
    obtain ⟨hx, hι⟩ := mem_gen hu
    set X := incV F H'.x with hX
    set Y := incV F H'.y with hY
    set U := mat u with hU
    set α := coA σ W.J H' u with hα
    set c := coC σ W.J H' u with hc
    have hcdef : fA σ W.J (U *ᵥ Y) Y = c := rfl
    have hxx : fA σ W.J X X = 0 := by rw [fA_incV, had.xx, map_zero]
    have hyy : fA σ W.J Y Y = 0 := by rw [fA_incV, had.yy, map_zero]
    have hxy : fA σ W.J X Y = 1 := by rw [fA_incV, had.xy, map_one]
    have hyx : fA σ W.J Y X = -1 := by
      have := fA_skew σ W.J hσ hJ X Y
      rw [hxy, map_one] at this
      linear_combination this
    have hιy : ∀ z, fA σ W.J (incV F (H'.ι *ᵥ z)) Y = 0 := fun z => by rw [fA_incV, (had.orth z).2, map_zero]
    have hιx : ∀ z, fA σ W.J (incV F (H'.ι *ᵥ z)) X = 0 := fun z => by rw [fA_incV, (had.orth z).1, map_zero]
    have hyι : ∀ z, fA σ W.J Y (incV F (H'.ι *ᵥ z)) = 0 := fun z => by
      have := fA_skew σ W.J hσ hJ (incV F (H'.ι *ᵥ z)) Y
      rw [hιy, map_zero] at this
      linear_combination this
    have hxι : ∀ z, fA σ W.J X (incV F (H'.ι *ᵥ z)) = 0 := fun z => by
      have := fA_skew σ W.J hσ hJ (incV F (H'.ι *ᵥ z)) X
      rw [hιx, map_zero] at this
      linear_combination this
    have hUyx : fA σ W.J (U *ᵥ Y) X = -1 := by
      have := fA_mat σ W.J u Y X
      rw [← hU, hx] at this
      rw [this, hyx]
    have hxUy : fA σ W.J X (U *ᵥ Y) = 1 := by
      have := fA_mat σ W.J u X Y
      rw [← hU, hx] at this
      rw [this, hxy]
    have hUyUy : fA σ W.J (U *ᵥ Y) (U *ᵥ Y) = 0 := by rw [hU, fA_mat, hyy]
    have hyUy : fA σ W.J Y (U *ᵥ Y) = -cA σ c := by
      rw [← hcdef, fA_skew σ W.J hσ hJ, neg_neg]

    have hβ : ∀ z : Fin d₁ → E, U *ᵥ incV F (H'.ι *ᵥ z) =
        incV F (H'.ι *ᵥ z) + (∑ j, inclR (F := F) (AF F) (z j) * α j) • X := by
      intro z
      obtain ⟨a, ha⟩ := hι (incV F z)
      rw [← incV_mulVec] at ha
      rw [ha]
      congr 2
      have h1 : fA σ W.J (U *ᵥ incV F (H'.ι *ᵥ z)) Y = a := by
        rw [ha, fA_add_left, fA_smul_left, hιy, hxy]; ring
      have h2 : incV F z = ∑ j, inclR (F := F) (AF F) (z j) • Pi.single j (1 : AE F E) := by
        funext k; simp [incV, Finset.sum_apply, Pi.single_apply]
      rw [← h1, incV_mulVec, h2, Matrix.mulVec_sum, Matrix.mulVec_sum, fA_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, fA_smul_left]
      rfl
    set w := U *ᵥ Y - Y - c • X with hw
    have hwX : fA σ W.J w X = 0 := by
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hUyx, hyx, hxx]; ring
    have hwY : fA σ W.J w Y = 0 := by
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hcdef, hyy, hxy]; ring
    have hwι : ∀ z : Fin d₁ → E, fA σ W.J w (incV F (H'.ι *ᵥ z)) = cA σ (∑ j, inclR (F := F) (AF F) (z j) * α j) := by
      intro z
      set β := ∑ j, inclR (F := F) (AF F) (z j) * α j
      have hpre : incV F (H'.ι *ᵥ z) = U *ᵥ (incV F (H'.ι *ᵥ z) - β • X) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hβ, hx]; abel
      have hUι : fA σ W.J (U *ᵥ Y) (incV F (H'.ι *ᵥ z)) = cA σ β := by
        rw [hpre, hU, fA_mat, fA_sub_right, fA_smul_right, hyι, hyx]; ring
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hUι, hyι, hxι]; ring
    have hww : c - cA σ c = -fA σ W.J w w := by
      rw [hw]
      simp only [fA_sub_left, fA_sub_right, fA_smul_left, fA_smul_right]
      rw [hUyUy, hcdef, hUyx, hyUy, hyy, hyx, hxUy, hxy, hxx]
      ring
    have hpair : w = Wv α := by
      have hinv : incM F W.J * incM F W.J⁻¹ = 1 := by
        unfold incM
        rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      have hv : w ᵥ* incM F W.J = Pv α := by
        funext i
        rw [vecMul_incM, hzc i, incV_add, incV_add, incV_smul, incV_smul, fA_add_right, fA_add_right,
          fA_smul_right, fA_smul_right, hwX, hwY, hwι]
        simp only [Pv, map_sum, map_mul, cA_inclR]
        ring
      calc w = w ᵥ* (incM F W.J * incM F W.J⁻¹) := by rw [hinv, Matrix.vecMul_one]
        _ = Wv α := by rw [← Matrix.vecMul_vecMul, hv]
    rw [hww, hpair]
end GlobalTheory.ThK.UnipDom.CoSkew
