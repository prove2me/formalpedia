-- Prove2me | solution 1 for GlobalTheory.OccRowVec.exists_vec_of_occRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:27:18.320555+00:00
-- url     : https://prove2.me/submissions/bee56fdf-167c-4795-bf5c-006b380d6411

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFixedVectorOfTypeOccurringInRows
import Theorems.hex_e5.hex_1b.Thm_GlobalTheory_OccRowVec_exists_ne_zero_ann
import Theorems.hex_fb.hex_a7.Thm_GlobalTheory_OccRowVec_finRep_coe
import Theorems.hex_e5.hex_4f.Thm_GlobalTheory_OccRowVec_finRep_irr
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_OccRowVec_mult_lev
import Theorems.hex_24.hex_26.Thm_GlobalTheory_OccRowVec_lev_triv
import Theorems.hex_86.hex_26.Thm_GlobalTheory_OccRowVec_levChi_flag_triv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_5c.hex_f9.Thm_Formalism_IndefR_Mult_postOn_apply
import Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory GlobalTheory.OccRowVec
open Representation
namespace GlobalTheory.OccRowVec
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) {s : ℕ}, A.fam.Ok s → Core R F → ∀ {n : ℕ} (PY : principalLevelFrame.RowPsi (Yc D 0) n) π, π ∈ principalLevelFrame.OccRows R.θ PY (R.MY 0) (fun b => (levS _ (R.βY 0) (R.dat0 (R.levR F b)))) (fun b => (levChi _ (R.βY 0) (R.dat0 (R.levR F b)))) (fun _ => R.e0) → ∃ v ∈ (principalLevelFrame.FinTyp.conjT π).S, v ≠ 0 ∧ principalLevelFrame.IsTypeVec (PY.ψ ⁻¹' levS _ (R.βY 0) (R.dat0 R.triv)) (fun _ => 1) v ∧ ∀ κ : G → Formalism.AUTREP.GAf D.host.E n, (∀ g, IsLevelLift (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (PY.ψ (κ g))) → ∑ g, RealDat.eC (A := A) D.what₂.embLL g • Formalism.L2.NG.rt D.host.E n (κ g) v = v := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F s _ _ n PY π hπ
  obtain ⟨b, hb⟩ := hπ
  obtain ⟨U, hU, hU0⟩ := (Submodule.ne_bot_iff _).1 hb
  have hU' : U ∈ goodPart R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F b)))
      (levChi _ (R.βY 0) (R.dat0 (R.levR F b))) R.e0 ⊓
      principalLevelFrame.isotIn (principalLevelFrame.actM PY (R.MY 0)) (principalLevelFrame.Minf R.θ PY (R.MY 0)) (principalLevelFrame.FinTyp.conjT π) := hU
  obtain ⟨hgood, hiso⟩ := Submodule.mem_inf.1 hU'
  obtain ⟨hMult, hker⟩ := Submodule.mem_inf.1 hgood
  have he0 : postOn (R.MY 0) R.e0 U = U := by
    have := LinearMap.mem_ker.1 hker
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    simpa using this
  unfold principalLevelFrame.isotIn at hiso
  rw [iSup_subtype'] at hiso
  obtain ⟨sF, hsF⟩ := Submodule.mem_iSup_iff_exists_finset.1 hiso
  rw [iSup_subtype'] at hsF
  have hΦ : ∀ (i : {x // x ∈ sF}) (g : Formalism.AUTREP.GAf D.host.E n) (x : (principalLevelFrame.FinTyp.conjT π).S),
      (i.1.1 : (principalLevelFrame.FinTyp.conjT π).S →ₗ[ℂ] MMap (R.MY 0)) (finRep (principalLevelFrame.FinTyp.conjT π) g x) =
        principalLevelFrame.actM PY (R.MY 0) g (i.1.1 x) := fun i g x => i.1.2.1 g x
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_ann (ι := {x // x ∈ sF}) (finRep (principalLevelFrame.FinTyp.conjT π))
    (principalLevelFrame.actM PY (R.MY 0)) (finRep_irr _) (fun i => i.1.1) hΦ hsF hU0
  refine ⟨(v : Formalism.AUTREP.GAf D.host.E n → ℂ), v.2, fun h => hv0 (Subtype.ext h), ?_, ?_⟩
  · intro κ hκ
    have hl := lev_triv R.toLevCh (R.βY 0) (R.levR F b) hκ
    have hU1 : principalLevelFrame.actM PY (R.MY 0) κ U = U := by
      apply MultilinearMap.ext
      intro w
      funext x
      rw [principalLevelFrame.actM_apply, mult_lev hMult w _ hl.1 x, hl.2, one_mul]
    have h1 := hv (MonoidAlgebra.of ℂ _ κ - 1) (by
      rw [map_sub, asAlgebraHom_of, map_one, LinearMap.sub_apply, hU1, Module.End.one_apply, sub_self])
    rw [map_sub, asAlgebraHom_of, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1
    rw [one_smul]
    exact congrArg Subtype.val h1
  · intro κ hκ
    have hHas : ∀ w, HasType (Yc D 0) (R.βY 0) (flag1L (R.dat0 R.triv)) (U w) := by
      intro w k hk h
      have hl := lev_triv R.toLevCh (R.βY 0) (R.levR F b) (x := k) hk
      have hl0 := lev_triv R.toLevCh (R.βY 0) R.triv (x := k) hk
      show U w (h * k) = levChi (Yc D 0) (R.βY 0) (R.dat0 R.triv) k * U w h
      rw [mult_lev hMult w _ hl.1 h, hl.2, hl0.2]
    have hchi : ∀ g, levChi (Yc D 0) (R.βY 0) (flagL (R.dat0 R.triv)) (PY.ψ (κ g)) = 1 := by
      intro g
      exact levChi_flag_triv R.toLevCh _ _
    have hU2 : ∑ g, RealDat.eC (A := A) D.what₂.embLL g • principalLevelFrame.actM PY (R.MY 0) (κ g) U = U := by
      apply MultilinearMap.ext
      intro w
      funext x
      have h1 := congrArg (fun T : MMap (R.MY 0) => T w x) he0
      simp only [postOn_apply] at h1
      rw [← h1]
      have hact : ∀ g, actG0 (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (U w) x = U w (x * PY.ψ (κ g)) := by
        intro g
        rw [level_action_spec (hHas w) ⟨_, hκ g⟩ (PY.ψ (κ g)) (hκ g) x, hchi g, inv_one, one_mul]
      have hL : (∑ g, RealDat.eC (A := A) D.what₂.embLL g • principalLevelFrame.actM PY (R.MY 0) (κ g) U) w x =
          ∑ g, RealDat.eC (A := A) D.what₂.embLL g * U w (x * PY.ψ (κ g)) := by
        rw [MultilinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [MultilinearMap.smul_apply, Pi.smul_apply, principalLevelFrame.actM_apply, smul_eq_mul]
      have hR : R.e0 (U w) x =
          ∑ g, RealDat.eC (A := A) D.what₂.embLL g * actG0 (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (U w) x := by
        show (∑ g, RealDat.eC (A := A) D.what₂.embLL g • actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) (U w) x = _
        rw [LinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hL, hR]
      exact Finset.sum_congr rfl fun g _ => by rw [hact g]
    have h1 := hv (∑ g, MonoidAlgebra.single (κ g) (RealDat.eC (A := A) D.what₂.embLL g) - 1) (by
      rw [map_sub, map_sum, map_one, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply]
      simp only [asAlgebraHom_single, LinearMap.smul_apply]
      rw [hU2, sub_self])
    rw [map_sub, map_sum, map_one, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
      sub_eq_zero] at h1
    simp only [asAlgebraHom_single, LinearMap.smul_apply] at h1
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    simpa [Submodule.coe_smul, finRep_coe] using h2
end GlobalTheory.OccRowVec
