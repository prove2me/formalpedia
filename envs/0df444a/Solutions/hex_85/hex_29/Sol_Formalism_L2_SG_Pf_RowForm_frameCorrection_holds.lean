-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.frameCorrection_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:51:26.417581+00:00
-- url     : https://prove2.me/submissions/0602c777-b0f6-46ec-b49c-a24b8b6a88e0

import Mathlib
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Definitions.hex_25.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohF
import Theorems.hex_89.hex_91.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_herm
import Theorems.hex_09.hex_90.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_swap
import Theorems.hex_94.hex_f2.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_iso_span
import Theorems.hex_1e.hex_f5.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_repr
import Theorems.hex_80.hex_69.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_isom
import Theorems.hex_e3.hex_70.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_inj_of_isom
import Theorems.hex_5f.hex_e6.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_e
import Theorems.hex_64.hex_b1.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_fix
import Theorems.hex_69.hex_35.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_sub_e
import Theorems.hex_0a.hex_1b.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ffMu_sub_f
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_dual_pair
import Theorems.hex_44.hex_d5.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_det
import Theorems.hex_c4.hex_bf.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_gmap_latSpan
import Theorems.hex_66.hex_af.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_gmap_inf
import Theorems.hex_92.hex_1f.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_lat_le
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a9.hex_c9.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_map_eq
import Theorems.hex_63.hex_35.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_map_mul
import Theorems.hex_0b.hex_db.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_maps
import Theorems.hex_5a.hex_b3.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_xsp_eq
import Theorems.hex_19.hex_c2.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_xsp_mapLF
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Saturated
open PI.DCRelEquiv.UnitaryGroupMassFormula (mem_orth_iff isom_app gmap_mul')
open LiftRowCohT
open LiftRowCohF
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution : FrameFixNeed X Y u u' := by
  intro s y β _ _ hP _ _
  have hγi : s.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := s.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap s.lin s.lam' = s.lam := s.rep.2.2.2.1
  have hβi : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := hP.1.1
  have hβΛ : Formalism.HermitianLatticesTheory.gmap β s.lam = s.lam := hP.1.2
  have hδi : β * s.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem hβi hγi
  have hδΛ : Formalism.HermitianLatticesTheory.gmap (β * s.lin) s.lam' = s.lam := by rw [gmap_mul', hγΛ, hβΛ]
  have hRL' : IsRowLat D (X.Fu u') s.lam' := (Y.rowsOK u').1 s.lam' s.mem'
  obtain ⟨f, L, hff, hef, hL, hzL, hΛ'⟩ := Y.split u' s.lam' s.mem'
  set e := (X.Fu u').e with he_def
  have hee : ∀ a b, (VS D).hT (e a) (e b) = 0 := (X.Fu u').e_iso
  have hfe : ∀ a b, (VS D).hT (f a) (e b) = if a = b then 1 else 0 := by
    intro a b
    rw [← ff_herm, hef]
    rcases eq_or_ne a b with rfl | h
    · simp
    · simp [h, Ne.symm h]

  have hA : Xsp (lf D (X.Fu u')) = Submodule.span D.host.E (Set.range e) := rfl
  have hX2 : Xsp y.1 = (Xsp (lf D (X.Fu u'))).map ((β * s.lin : (VS D).V ≃ₗ[D.host.E] (VS D).V) :
      (VS D).V →ₗ[D.host.E] (VS D).V) := by
    rw [liftT_xsp_eq, ← hP.2.1 D.R.rS, ← liftT_xsp_eq]
    show (Xsp (mapLF s.lin (lf D (X.Fu u')))).map _ = _
    rw [liftT_xsp_mapLF _ hγi, ← liftT_map_mul]

  set δ : (VS D).V ≃ₗ[D.host.E] (VS D).V := β * s.lin with hδ
  set x : Fin D.R.rS → (VS D).V := fun b => δ.symm (y.1.fl.e b) with hx_def
  have hxδ : ∀ b, δ (x b) = y.1.fl.e b := fun b => δ.apply_symm_apply _
  have hxA : ∀ b, x b ∈ Submodule.span D.host.E (Set.range e) := by
    intro b
    have hm : y.1.fl.e b ∈ Xsp y.1 := Submodule.subset_span ⟨b, rfl⟩
    rw [hX2] at hm
    obtain ⟨w, hw, hwe⟩ := hm
    have hxw : x b = w := by
      simp only [hx_def]
      rw [← hwe]
      simp
    rw [hxw]
    exact hw
  have hxi : LinearIndependent D.host.E x :=
    y.1.fl.e_indep.map' (δ.symm : (VS D).V →ₗ[D.host.E] (VS D).V) (LinearEquiv.ker _)
  have hxe : ∀ b, x b = ∑ a, (VS D).hT (f a) (x b) • e a := fun b => ff_repr hfe (hxA b)
  have hdet := ff_det hxi hxe
  set T := Matrix.of (fun a b => (VS D).hT (f a) (x b)) with hT
  have hUT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.2 hdet)
  set g : Fin D.R.rS → (VS D).V := fun b => ∑ c, starRingEnd D.host.E (T⁻¹ b c) • f c with hg_def
  have hxx : ∀ a b, (VS D).hT (x a) (x b) = 0 := by
    intro a b
    rw [← isom_app hδi (x a) (x b), hxδ, hxδ]
    exact y.1.fl.e_iso a b
  have hgg : ∀ a b, (VS D).hT (g a) (g b) = 0 := by
    intro a b
    simp [hg_def, map_sum, hff]
  have hxg : ∀ a b, (VS D).hT (x a) (g b) = if a = b then 1 else 0 := ff_dual_pair x T⁻¹ hUT
  have hxH : ∀ a, x a ∈ ffH e f := fun a => Submodule.span_mono Set.subset_union_left (hxA a)
  have hgH : ∀ a, g a ∈ ffH e f := fun a =>
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨c, rfl⟩))

  have hiso := ffMu_isom hee hff hef hfe hxx hgg hxg hxH hgH
  set μ := LinearEquiv.ofInjectiveEndo (ffMu e f x g) (ff_inj_of_isom hiso) with hμ_def
  have hμ : ∀ v, μ v = ffMu e f x g v := fun v => rfl
  have hμi : μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := fun a b => by rw [hμ, hμ]; exact hiso a b
  have hμe : ∀ b, μ (e b) = x b := fun b => by rw [hμ]; exact ffMu_e hee hfe b
  have hμL : ∀ v ∈ L, μ v = v := fun v hv => by
    rw [hμ]; exact ffMu_fix (fun a => (hL v hv a).2) (fun a => (hL v hv a).1)
  have hAiso : ∀ v ∈ Submodule.span D.host.E (Set.range e), ∀ w ∈ Submodule.span D.host.E (Set.range e),
      (VS D).hT v w = 0 := fun v hv w hw => ff_iso_span hee hv hw
  have hμo : ∀ v ∈ orth (VS D) (Xsp (lf D (X.Fu u'))), μ v - v ∈ Xsp (lf D (X.Fu u')) := by
    intro v hv
    have h2 : ∀ a, (VS D).hT (e a) v = 0 := fun a => mem_orth_iff.1 hv (e a) (Submodule.subset_span ⟨a, rfl⟩)
    rw [hμ, ffMu_sub_e h2, hA]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.sub_mem _ (hxA a) (Submodule.subset_span ⟨a, rfl⟩))
  have hμX : ∀ v ∈ Xsp (lf D (X.Fu u')), μ v ∈ Xsp (lf D (X.Fu u')) := by
    intro v hv
    have ho : v ∈ orth (VS D) (Xsp (lf D (X.Fu u'))) := mem_orth_iff.2 fun w hw => hAiso w hw v hv
    have := Submodule.add_mem _ (hμo v ho) hv
    rwa [sub_add_cancel] at this

  set Yf := Submodule.span D.host.E (Set.range f) with hYf
  have hYiso : ∀ a ∈ Yf, ∀ b ∈ Yf, (VS D).hT a b = 0 := fun a ha b hb => ff_iso_span hff ha hb
  have hμY : ∀ v ∈ Yf, μ v ∈ Yf := by
    intro v hv
    have h1 : ∀ a, (VS D).hT (f a) v = 0 := fun a => hYiso _ (Submodule.subset_span ⟨a, rfl⟩) _ hv
    have hd : μ v - v ∈ Yf := by
      rw [hμ, ffMu_sub_f h1]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.subset_span ⟨a, rfl⟩))
      exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    have := Submodule.add_mem _ hd hv
    rwa [sub_add_cancel] at this
  have hYmap : Yf.map (μ : (VS D).V →ₗ[D.host.E] (VS D).V) = Yf := liftT_map_eq hμY
  have hμYs : ∀ v ∈ Yf, μ.symm v ∈ Yf := by
    intro v hv
    rw [← hYmap] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using hw

  have hMeXS : XLam s.lam' (lf D (X.Fu u')) = latSpan (aaS D) e := hRL'.2.2
  have hy' : XLam s.lam y.1 = latSpan (aaS D) y.1.fl.e := y.2.2.2.2
  have e1 : Formalism.HermitianLatticesTheory.gmap δ (latSpan (aaS D) x) = Formalism.HermitianLatticesTheory.gmap δ (latSpan (aaS D) e) := by
    rw [ff_gmap_latSpan, show (fun b => δ (x b)) = y.1.fl.e from funext hxδ, ← hy', ← hMeXS]
    unfold XLam
    rw [ff_gmap_inf, hδΛ, hX2]
  have e2 : latSpan (aaS D) x = latSpan (aaS D) e :=
    Submodule.map_injective_of_injective (f := ((δ : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars
      (𝓞 D.host.E))) δ.injective e1
  have hμMe : Formalism.HermitianLatticesTheory.gmap μ (latSpan (aaS D) e) = latSpan (aaS D) e := by
    rw [ff_gmap_latSpan, show (fun b => μ (e b)) = x from funext hμe, e2]
  have h1 : ∀ v ∈ latSpan (aaS D) e, μ v ∈ latSpan (aaS D) e := fun v hv => liftT_maps hμMe hv
  have h2 : ∀ v ∈ latSpan (aaS D) e, μ.symm v ∈ latSpan (aaS D) e := by
    intro v hv
    rw [← hμMe] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using hw

  have hU : Formalism.HermitianLatticesTheory.dual (VS D).hT s.lam' = s.lam' := hRL'.2.1.2.1
  have hMf : ∀ v ∈ latSpan (fun a => (aaS D a)⁻¹) f, v ∈ Yf := by
    intro v hv
    have hle : latSpan (fun a => (aaS D a)⁻¹) f ≤ Yf.restrictScalars (𝓞 D.host.E) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, t, -, rfl⟩
      exact Yf.smul_mem t (Submodule.subset_span ⟨a, rfl⟩)
    exact hle hv
  have hLY : ∀ l ∈ L, ∀ v ∈ Yf, (VS D).hT l v = 0 := by
    intro l hl v hv
    have hle : Yf ≤ LinearMap.ker ((VS D).hT l) :=
      Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact LinearMap.mem_ker.2 (ff_swap (hL l hl a).2))
    exact LinearMap.mem_ker.1 (hle hv)
  have hle1 : Formalism.HermitianLatticesTheory.gmap μ s.lam' ≤ s.lam' :=
    ff_lat_le hΛ' hU hMf hYiso hLY hμi h1 h2 hμL hμYs
  have hμsi : μ.symm ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := fun a b => by
    rw [← isom_app hμi (μ.symm a) (μ.symm b)]
    simp
  have hle2 : Formalism.HermitianLatticesTheory.gmap μ.symm s.lam' ≤ s.lam' :=
    ff_lat_le hΛ' hU hMf hYiso hLY hμsi h2 (by simpa using h1)
      (fun v hv => (μ.symm_apply_eq).2 (hμL v hv).symm) (by simpa using hμY)
  have hμΛ : Formalism.HermitianLatticesTheory.gmap μ s.lam' = s.lam' :=
    le_antisymm hle1 fun v hv => ⟨μ.symm v, hle2 ⟨v, hv, rfl⟩, μ.apply_symm_apply v⟩

  have hδ'i : δ * μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem hδi hμi
  have hzs : s.frame.fl.z = s.lin (X.Fu u').z := by
    simp [GTerm.frame, mapLF, dif_pos hγi, Formalism.L2.SG.TermOp.mapFlag]
  have hz : (δ * μ) (X.Fu u').z = y.1.fl.z := by
    show β (s.lin (μ (X.Fu u').z)) = _
    rw [hμL _ hzL, ← hzs]
    exact hP.2.2.1
  have hyz : y.1.zt = y.1.fl.z := y.2.1.2
  refine ⟨μ, hμi, hμΛ, hμX, hμo, 1, one_mem_NLam _ _, 1, one_mem_NLam _ _, ?_, ?_⟩
  · intro a
    rw [mapLF, dif_pos hδ'i]
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [frame, FlagG.fvec, Fin.snoc_last]
      exact hz
    · simp only [frame, FlagG.fvec, Fin.snoc_castSucc]
      show (δ * μ) (e b) = y.1.fl.e b
      rw [show (δ * μ) (e b) = δ (μ (e b)) from rfl, hμe b]
      exact hxδ b
  · rw [mapLF, dif_pos hδ'i]
    show (δ * μ) (X.Fu u').z = y.1.zt
    rw [hyz]
    exact hz
end Formalism.L2.SG.Pf.RowForm
