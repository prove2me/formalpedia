-- Prove2me | solution 1 for GlobalTheory.Mem.HFld.Transp.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:34.790008+00:00
-- url     : https://prove2.me/submissions/67b617ea-6623-4e9e-a8b3-b569583e0dbc

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
import Definitions.hex_d6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsLiftsHeckeOperatorsCommute
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Definitions.hex_bd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAlgebraicSetHeckeFieldsSplit
import Theorems.hex_6c.hex_13.Thm_GlobalTheory_Mem_HFld_Transp_chiC_apply
import Theorems.hex_bb.hex_06.Thm_GlobalTheory_Mem_HFld_Transp_qC_xi
import Theorems.hex_cd.hex_b2.Thm_GlobalTheory_Mem_HFld_Transp_rowTyQ_congr
import Theorems.hex_6e.hex_28.Thm_GlobalTheory_Mem_HFld_Transp_mtTyQ_congr
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_Col_GSD_finiteDimensional_EqFun
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_Col_LevFam_glue_coefMap_reidx
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_bb.hex_4a.Thm_Formalism_L2_Col_coefMap_comp_inv
import Theorems.hex_04.hex_59.Thm_Formalism_L2_Col_extChi_coefMap
import Theorems.hex_84.hex_c2.Thm_Formalism_L2_Col_hfs_splitAll_rd_reidx
import Theorems.hex_19.hex_0a.Thm_Formalism_L2_Col_hfs_splitAll_sq_reidx
import Theorems.hex_98.hex_c7.Thm_Formalism_L2_Col_lamK_coefMap
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_bc.hex_bd.Thm_Formalism_L2_Col_mtTyQ_coefMap
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_8d.hex_90.Thm_Formalism_L2_Col_rowTyQ_coefMap
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_InertSame_heckeCommAll_all
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HFld GlobalTheory.Mem.HFld.Transp
open Formalism.L2.Col Polynomial
set_option maxHeartbeats 6000000
namespace GlobalTheory.Mem.HFld.Transp
theorem _root_.solution (B0 : Base) (px0 : PreX B0.toPre) (I0 : Col2.ColIn B0 px0) (B : Base) (px : PreX B.toPre)
    (I : Col2.ColIn B px) (hX0 : B0.fields.Ok) (hI0 : I0.Ok) (hI : I.Ok) (hcfg : SameCfg B px I B0 px0 I0)
    (ι : B0.LL →+* B.LL) (hι : B.embLL.comp ι = B0.embLL) (a : I.ι) :
    ∃ a0 : I0.ι, (∀ p : B0.LL[X], HeckePolyFor (heckeFamAll (rowPts B0.wts I0.Ch I0.sel (I0.tup a0)) ∅) p →
        (p.map ι).Splits → HeckeFieldsInAll (rowPts B.wts I.Ch I.sel (I.tup a)) ∅) ∧
      ∀ j : Fin B.R.m, ∀ p : B0.LL[X],
        HeckePolyFor (heckeFamAll (liftPts B0.wts I0.Ch I0.sel (I0.tup a0) (j.1 + 1)) ∅) p →
        (p.map ι).Splits → HeckeFieldsInAll (liftPts B.wts I.Ch I.sel (I.tup a) (j.1 + 1)) ∅ := by
  obtain ⟨hP, -, hXi, hpiG, hchi, hq⟩ := hcfg
  have hQa := qC_xi hI a
  have hxr := hI.xi_reads a
  have hchiA := chiC_apply I
  obtain ⟨P, LL, embLL, hcx, embE, hφ, LL0, _, Ks, _, _, _, _, _, _, _, _⟩ := B
  obtain ⟨P0, LL', embLL', hcx', embE', hφ', LL0', g0, Ks', k1, k2, k3, k4, k5, k6, k7, k8⟩ := B0
  obtain rfl : P = P0 := hP
  change LL' →+* LL at ι
  have hι' : ∀ x, embLL (ι x) = embLL' x := fun x => RingHom.congr_fun hι x
  have hE : embE = ι.comp embE' := by
    ext x
    apply embLL.injective
    have h1 := RingHom.congr_fun hφ x
    have h2 := RingHom.congr_fun hφ' x
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [h1, hι', h2]
  subst hE
  obtain ⟨piG, _, _, _, piT, _, _, _, _, _, _, _, _, _, _, _, _⟩ := px
  obtain ⟨piG', _, _, _, piT', _, _, _, _, _, _, _, _, _, _, _, _⟩ := px0
  obtain rfl : piG = piG' := eq_of_heq hpiG
  have hXi' := eq_of_heq hXi
  obtain ⟨a0, ha0⟩ : ∃ a0, I0.xi a0 = I.xi a := by
    have h : I.xi a ∈ Set.range I.xi := ⟨a, rfl⟩
    rw [hXi'] at h
    exact h
  have hQ : I.Q a = I0.Q a0 := by
    rw [← hQa, ← qC_xi hI0 a0, ha0]
    exact congrFun (eq_of_heq hq) _
  have htup : (I.tup a).1 = chrMap ι (I0.tup a0).1 := by
    refine hxr.inj ?_
    intro x
    rw [← ha0]
    refine (hI0.xi_reads a0 x).trans ?_
    exact (hι' _).symm
  have hchi' := eq_of_heq hchi
  have hch : ∀ (j : Fin P.R.m) w, I.Ch.chi j w = (Units.map ι.toMonoidHom).comp (I0.Ch.chi j w) := by
    intro j w
    ext u
    apply embLL.injective
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 P.host.E ⧸ w.1.asIdeal)
    have hu : IsUnit (Ideal.Quotient.mk w.1.asIdeal y) := hy ▸ u.isUnit
    have hu' : hu.unit = u := Units.ext (by rw [IsUnit.unit_spec]; exact hy)
    have h1 := congrFun (congrFun (congrFun hchi' j) w.1) y
    rw [hchiA j w y hu, chiC_apply I0 j w y hu, hu'] at h1
    refine h1.trans ?_
    exact (hι' _).symm
  let B0' : Base := ⟨P, LL', embLL', hcx', embE', hφ', LL0', g0, Ks', k1, k2, k3, k4, k5, k6, k7, k8⟩
  have hQ' : QE I.sel (I.tup a).1 = QE I0.sel (I0.tup a0).1 := hQ
  have hca : ∀ w s, chiAt I.Ch w s = (Units.map ι.toMonoidHom).comp (chiAt I0.Ch w s) := by
    intro w s
    unfold chiAt
    rw [← extChi_coefMap]
    exact congrArg (fun f => extChi f s) (funext fun j => hch j w)
  have hA : rowTyK (R := P.R) I.Ch = (rowTyK (R := P.R) I0.Ch).coefMap ι := by
    funext w
    exact congrArg (Lev.mk (HKJ (𝓞 P.host.E ⧸ w.1.asIdeal) (P.R.N P.R.m - 1) P.R.r P.R.t P.R.m))
      ((congrArg (fun χ => lamK χ (P.R.N P.R.m - 1) P.R.r (List.replicate P.R.m P.R.t)) (funext (hca w))).trans
        (lamK_coefMap ι _ _ _))
  have hAm : ∀ k, mtTyK (R := P.R) I.Ch k = (mtTyK (R := P.R) I0.Ch k).coefMap ι := by
    intro k
    funext w
    have h : (fun _ : ℕ => (chiAt I.Ch w (k - 1))⁻¹) =
        fun _ : ℕ => (Units.map ι.toMonoidHom).comp (chiAt I0.Ch w (k - 1))⁻¹ :=
      funext fun _ => (congrArg (·⁻¹) (hca w (k - 1))).trans (coefMap_comp_inv ι _)
    exact congrArg (Lev.mk (HKV (𝓞 P.host.E ⧸ w.1.asIdeal) P.R.nV P.R.r P.R.t))
      ((congrArg (fun χ => lamK χ P.R.nV P.R.r [P.R.t]) h).trans (lamK_coefMap ι _ _ _))
  have hB : ∀ Pp : {Pp // Pp ∈ QE I.sel (I.tup a).1},
      rowTyQ P.R (I.tup a).1 (QE I.sel (I.tup a).1) Pp =
        (rowTyQ P.R (I0.tup a0).1 (QE I0.sel (I0.tup a0).1) ⟨Pp.1, hQ' ▸ Pp.2⟩).coefMap ι := by
    intro Pp
    rw [← rowTyQ_coefMap (L := LL) (ι := ι) P.R (I0.tup a0) (QE I0.sel (I0.tup a0).1) ⟨Pp.1, hQ' ▸ Pp.2⟩]
    exact rowTyQ_congr P.R htup Pp _
  have hBm : ∀ Pp : {Pp // Pp ∈ QE I.sel (I.tup a).1},
      mtTyQ P.R (I.tup a).1 (QE I.sel (I.tup a).1) Pp =
        (mtTyQ P.R (I0.tup a0).1 (QE I0.sel (I0.tup a0).1) ⟨Pp.1, hQ' ▸ Pp.2⟩).coefMap ι := by
    intro Pp
    rw [← mtTyQ_coefMap (L := LL) (ι := ι) P.R (I0.tup a0) (QE I0.sel (I0.tup a0).1) ⟨Pp.1, hQ' ▸ Pp.2⟩]
    exact mtTyQ_congr P.R htup Pp _
  have hTy : rowTyKK (R := P.R) I.Ch I.sel (I.tup a) =
      ((rowTyKK (R := P.R) I0.Ch I0.sel (I0.tup a0)).coefMap ι).reidx (congrArg (uSG _) hQ') :=
    LevFam.glue_coefMap_reidx ι hQ' _ _ _ _ hA hB
  have hTyL : ∀ k, mtTyKK (R := P.R) I.Ch I.sel (I.tup a) k =
      ((mtTyKK (R := P.R) I0.Ch I0.sel (I0.tup a0) k).coefMap ι).reidx (congrArg (uSG _) hQ') := fun k =>
    LevFam.glue_coefMap_reidx ι hQ' _ _ _ _ (hAm k) hBm
  refine ⟨a0, fun p hp hsp => ?_, fun j p hp hsp => ?_⟩
  · unfold HeckeFieldsInAll rowPts mtildeKGSD at *
    rw [hTy]
    have hfd := GSD.finiteDimensional_EqFun _ (mtildeKOk B0'.wts I0.Ch I0.sel (I0.tup a0) hX0)
    have key := hfs_splitAll_sq_reidx (X := B0'.fields) (L := LL) ι (congrArg (uSG _) hQ') B0'.wts.sgTrue
      (rowTyKK (R := P.R) I0.Ch I0.sel (I0.tup a0)) ∅ hfd (GlobalTheory.InertSame.heckeCommAll_all _ _) hp hsp
    exact key
  · unfold HeckeFieldsInAll liftPts mtKGSD at *
    rw [hTyL]
    have hfd := GSD.finiteDimensional_EqFun _ (mtKOk B0'.wts I0.Ch I0.sel (I0.tup a0) hX0 (j.1 + 1))
    have key := hfs_splitAll_rd_reidx (X := B0'.fields) (L := LL) ι (congrArg (uSG _) hQ') (B0'.wts.lamV (j.1 + 1))
      (mtTyKK (R := P.R) I0.Ch I0.sel (I0.tup a0) (j.1 + 1)) ∅ hfd (GlobalTheory.InertSame.heckeCommAll_all _ _) hp hsp
    exact key
end GlobalTheory.Mem.HFld.Transp
