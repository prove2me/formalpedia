-- Prove2me | solution 1 for UpperTheory.V.Loc.triLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:24.004491+00:00
-- url     : https://prove2.me/submissions/83a8cdc4-0eb4-45de-b474-f6ca7a8551c1

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_e8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDiag
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_55.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusLiftToNilpotentThickening
import Definitions.hex_f5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUnipotentFromTorusCoords
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusCoordsOfUnipotent
import Definitions.hex_ef.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ContinuousUnitsInvOfContinuousCoeFiniteQpAlgebra
import Definitions.hex_2c.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsContinuousIsGamOfTorusCocycle
import Definitions.hex_05.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ConjugateRestrictionOpenNormal
import Definitions.hex_56.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCocycleExtensionOfConjugationInvariantRest
import Definitions.hex_c1.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFiniteCocyclesIffRestrictSubgroupMem
import Definitions.hex_3a.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineTriangularIffOfCharData
import Definitions.hex_31.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCrystallineTriangularLiftOfMemFiniteCocycl
import Definitions.hex_a2.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineTriangularIffMemFiniteCocyclesOfCha
import Definitions.hex_39.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TorsionDatumFiniteCocyclesBaseChange
import Definitions.hex_f4.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TorsionDatumFiniteCocyclesCompare
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriLift
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_FundCont_LatCont_add
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_18.hex_3b.Thm_P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0
import Theorems.hex_ca.hex_93.Thm_P2M_UpperTheory_V_Loc_Tor_continuous__2_0703c0a60623
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_38.hex_8b.Thm_UpperTheory_V_Loc_Tor_Good_chars
import Theorems.hex_81.hex_cb.Thm_UpperTheory_V_Loc_Tor_adjointSuperdiagRep_apply
import Theorems.hex_36.hex_fa.Thm_UpperTheory_V_Loc_chRep_apply
import Theorems.hex_5e.hex_54.Thm_UpperTheory_V_Loc_contAction_chRep
import Theorems.hex_98.hex_2e.Thm_UpperTheory_V_Loc_contAction_colRep
import Theorems.hex_f5.hex_b2.Thm_UpperTheory_V_Loc_continuous_triM
import Theorems.hex_2a.hex_18.Thm_UpperTheory_V_Loc_isCrys_isDR_sub_quot
import Theorems.hex_43.hex_bc.Thm_UpperTheory_V_Loc_triDiag
import Theorems.hex_cc.hex_be.Thm_UpperTheory_V_Loc_z1fDesc
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_b6.hex_90.Thm_UpperTheory_conjugate_restriction_open_normal
import Theorems.hex_fa.hex_71.Thm_UpperTheory_continuous_units_inv_of_continuous_coe_finite_Qp_algebra
import Theorems.hex_0a.hex_16.Thm_UpperTheory_exists_cocycle_extension_of_conjugation_invariant_restriction
import Theorems.hex_80.hex_af.Thm_UpperTheory_exists_continuous_isGam_of_torus_cocycle
import Theorems.hex_c0.hex_ec.Thm_UpperTheory_exists_crystalline_triangular_lift_of_mem_finiteCocycles
import Theorems.hex_ed.hex_a4.Thm_UpperTheory_exists_torus_coords_of_unipotent
import Theorems.hex_8f.hex_07.Thm_UpperTheory_exists_torus_lift_to_nilpotent_thickening
import Theorems.hex_20.hex_11.Thm_UpperTheory_exists_unipotent_from_torus_coords
import Theorems.hex_ab.hex_15.Thm_UpperTheory_isCrystalline_triangular_iff_mem_finiteCocycles_of_charData
import Theorems.hex_c8.hex_7f.Thm_UpperTheory_isCrystalline_triangular_iff_of_charData
import Theorems.hex_9d.hex_03.Thm_UpperTheory_mem_finiteCocycles_iff_restrict_subgroup_mem
import Theorems.hex_b5.hex_0e.Thm_UpperTheory_torsionDatum_finiteCocycles_baseChange
import Theorems.hex_c3.hex_aa.Thm_UpperTheory_torsionDatum_finiteCocycles_compare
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc.TriangularDeformation
open Topology
private theorem lcr_iff {l : ℕ} [Fact l.Prime] {B : Type} [CommRing B] [Algebra ℚ_[l] B] (H : Subgroup (GQ l))
    (u : GQ l →* GG 3 B) (h : ∀ g ∈ H, (u g).right = 1) : LCr H u ↔ IsCr H.subtype (colRep (resH u H h)) := by
  refine ⟨fun ⟨ρ, hρ, hc⟩ => ?_, fun hc => ⟨_, fun _ => rfl, hc⟩⟩
  have : resH u H h = ρ := MonoidHom.ext fun g => (hρ g).symm
  rwa [this]
private theorem chi_res {G B : Type} [Group G] [CommRing B] {η : G →* ℤˣ} (T : Tor η B) (H : Subgroup G)
    (hH : ∀ g ∈ H, η g = 1) :
    ((chRep T.χ2).comp H.subtype : Representation B H B) = chRep (T.ch H hH 0 / T.ch H hH 2) := by
  refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
  change (T.χ2 g : B) * v = ((T.t g 0 / T.t g 2 : Bˣ) : B) * v
  rw [Tor.χ2_apply, hH g g.2]
  simp
private theorem gam_sub {G B : Type} [Group G] [CommRing B] [TopologicalSpace G] [TopologicalSpace B]
    [IsTopologicalRing B] {η : G →* ℤˣ} {T : Tor η B} {h : B} {β : G → B × B} {γ γ' : G → B}
    (cγ : Continuous γ) (cγ' : Continuous γ') (g1 : T.IsGam h β γ) (g2 : T.IsGam h β γ') :
    γ' - γ ∈ Z1 (chRep T.χ2) := by
  refine ⟨cγ'.sub cγ, fun g g' => ?_⟩
  simp only [Pi.sub_apply, chRep_apply, g1 g g', g2 g g']
  ring
private theorem gam_add {G B : Type} [Group G] [CommRing B] [TopologicalSpace G] [TopologicalSpace B]
    [IsTopologicalRing B] {η : G →* ℤˣ} {T : Tor η B} {h : B} {β : G → B × B} {γ δ : G → B}
    (g1 : T.IsGam h β γ) (hδ : δ ∈ Z1 (chRep T.χ2)) : T.IsGam h β (γ + δ) := by
  intro g g'
  simp only [Pi.add_apply, chRep_apply, g1 g g', hδ.2 g g']
  ring
private theorem gamDiff : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] {η : GQ l →* ℤˣ} {Ψ : GQ l →* Eˣ} {H : Subgroup (GQ l)} {e : ℕ} (hD : TriDat η Ψ H e) {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B] [IsTopologicalRing B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (T : Tor η B), T.Good π Ψ → ∀ (h : B) (β : GQ l → B × B) (γ γ' : GQ l → B) (u u' : GQ l →* GG 3 B), Continuous β → Continuous γ → Continuous γ' → (∀ g, π (β g).1 = 0) → T.IsGam h β γ → T.IsGam h β γ' → T.Coord h β γ u → T.Coord h β γ' u' → LCr H u → (LCr H u' ↔ γ' - γ ∈ UpperTheory.V.Loc.finiteCocycles (MonoidHom.id (GQ l)) (chRep T.χ2)) := by
  intro hP l _ E _ _ _ _ _ η Ψ H e hD B _ _ _ _ _ _ _ _ _ _ π hπ T hT h β γ γ' u u' cβ cγ cγ' hβ g1 g2 c1 c2 hu
  haveI := hD.normal
  haveI := hD.fin
  have hφ : IsOpenEmbedding H.subtype := hD.isOpen.isOpenEmbedding_subtypeVal
  have r1 : ∀ g ∈ H, (u g).right = 1 := fun g hg => (c1.right g).trans (hD.ηH g hg)
  have r2 : ∀ g ∈ H, (u' g).right = 1 := fun g hg => (c2.right g).trans (hD.ηH g hg)
  rw [lcr_iff H u r1] at hu
  have key := (UpperTheory.isCrystalline_triangular_iff_mem_finiteCocycles_of_charData hP H.subtype hφ π hπ (hT.chars hD) (fun g => (β g).1) (fun g => (β g).2)
    (fun g => γ g + h * (β g).1 * (β g).2) (resH u H r1) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun g => c1.mat g) (fun g => hβ g) hu (fun g => γ' g + h * (β g).1 * (β g).2) (resH u' H r2) (by fun_prop)
    (fun g => c2.mat g)).2
  rw [lcr_iff H u' r2, key, z1fDesc (MonoidHom.id _) (chRep T.χ2) H _ (gam_sub cγ cγ' g1 g2), chi_res T H hD.ηH]
  have : ((fun g : H => γ' g + h * (β g).1 * (β g).2) - fun g : H => γ g + h * (β g).1 * (β g).2) =
      fun g : H => (γ' - γ) g := by
    funext g
    simp
  rw [this]
  rfl
private theorem nE_mul {B : Type} [CommRing B] (c : B) (t : Fin 3 → Bˣ) (x y z : B) :
    (nE c : Matrix (Fin 3) (Fin 3) B) * triM t x y z = triM t x y (z + c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nE, triM, Matrix.mul_apply, Fin.sum_univ_three]
  ring
private theorem theta_nE {B : Type} [CommRing B] (c : B) : theta (nE c) = nE (-c) := by
  apply Units.ext
  rw [theta_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nE, Jmat, Matrix.mul_apply, Fin.sum_univ_three, Fin.rev]
private theorem triM_nE {B : Type} [CommRing B] (c : B) (t : Fin 3 → Bˣ) (x y z : B) :
    triM t x y z * (nE c : Matrix (Fin 3) (Fin 3) B) =
      (nE (((t 0 / t 2 : Bˣ) : B) * c) : Matrix (Fin 3) (Fin 3) B) * triM t x y z := by
  have e : ((t 0 / t 2 : Bˣ) : B) * t 2 = t 0 := by rw [← Units.val_mul, div_mul_cancel]
  rw [nE_mul]
  generalize ((t 0 / t 2 : Bˣ) : B) = q at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nE, triM, Matrix.mul_apply, Fin.sum_univ_three]
  rw [← e]
  ring
private theorem conj_nE {G B : Type} [Group G] [CommRing B] {η : G →* ℤˣ} {T : Tor η B} {h : B} {β : G → B × B}
    {γ : G → B} {u : G →* GG 3 B} (hu : T.Coord h β γ u) (s : G) (c : B) :
    u s * GG.ofGL (nE c) = GG.ofGL (nE (T.χ2 s * c)) * u s := by
  refine SemidirectProduct.ext ?_ (by simp)
  have hm : ((u s).left : Matrix (Fin 3) (Fin 3) B) = _ := hu.mat s
  apply Units.ext
  rcases Int.units_eq_one_or (η s) with hs | hs <;>
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, hu.right, hs,
      sgnAct_one, sgnAct_neg_one, theta_nE, Units.val_mul, hm, triM_nE, Tor.χ2_apply] <;> simp
private theorem gamCr : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] {η : GQ l →* ℤˣ} {Ψ : GQ l →* Eˣ} {H : Subgroup (GQ l)} {e : ℕ} (hD : TriDat η Ψ H e) {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B] [IsTopologicalRing B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (T : Tor η B), T.Good π Ψ → ∀ (h : B), 2 * h = 1 → ∀ β ∈ UpperTheory.V.Loc.finiteCocycles (MonoidHom.id (GQ l)) T.M1, (∀ g, π (β g).1 = 0) → ∃ (γ : GQ l → B) (u : GQ l →* GG 3 B), Continuous γ ∧ T.IsGam h β γ ∧ T.Coord h β γ u ∧ LCr H u := by
  intro hP l _ E _ _ _ _ _ η Ψ H e hD B _ _ _ _ _ _ _ _ _ _ π hπ T hT h hh β hβ hβ0
  haveI := hD.normal
  haveI := hD.fin
  have hφ : IsOpenEmbedding H.subtype := hD.isOpen.isOpenEmbedding_subtypeVal
  have cβ : Continuous β := hβ.1.1
  obtain ⟨γ, cγ, gγ⟩ := UpperTheory.exists_continuous_isGam_of_torus_cocycle hP hD π hπ T hT h β hβ.1
  obtain ⟨u, cu⟩ := UpperTheory.exists_unipotent_from_torus_coords T h hh β γ hβ.1.2 gγ
  have r1 : ∀ g ∈ H, (u g).right = 1 := fun g hg => (cu.right g).trans (hD.ηH g hg)
  obtain ⟨hx, hy⟩ := (UpperTheory.mem_finiteCocycles_iff_restrict_subgroup_mem hD π hπ T hT β hβ.1).1 hβ
  have hch := hT.chars hD
  obtain ⟨z, ρ, cz, hρ, hcr⟩ := UpperTheory.exists_crystalline_triangular_lift_of_mem_finiteCocycles hP H.subtype hφ π hπ hch _ hx _ hy (fun g => hβ0 g)
  have cx : Continuous fun g : H => (β g).1 := by fun_prop
  have cy : Continuous fun g : H => (β g).2 := by fun_prop
  have diff := UpperTheory.isCrystalline_triangular_iff_mem_finiteCocycles_of_charData hP H.subtype hφ π hπ hch _ _ z ρ cx cy cz hρ (fun g => hβ0 g) hcr
  set z₀ : H → B := fun g => γ g + h * (β g).1 * (β g).2 with hz₀
  have cz₀ : Continuous z₀ := by fun_prop
  have hc : z - z₀ ∈ Z1 ((chRep T.χ2).comp H.subtype : Representation B H B) := by
    rw [chi_res T H hD.ηH, ← neg_sub]
    exact Submodule.neg_mem _ (diff z₀ (resH u H r1) cz₀ (fun g => cu.mat g)).1
  have cχ := T.continuous_χ2 hD.ηlc hT.cont hT.cont_inv
  have cρ : Continuous fun g => (ρ g : Matrix (Fin 3) (Fin 3) B) := by
    simp only [hρ]
    exact continuous_triM hch.cont cx cy cz
  have fac : ∀ g : H, GG.ofGL (ρ g) = GG.ofGL (nE ((z - z₀) g)) * u g := by
    intro g
    refine SemidirectProduct.ext (Units.ext ?_) (by simp [r1 g g.2])
    have hm : ((u g).left : Matrix (Fin 3) (Fin 3) B) = _ := cu.mat g
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, sgnAct_one,
      Units.val_mul, hm, nE_mul, hρ, Pi.sub_apply, hz₀, add_sub_cancel]
    rfl
  obtain ⟨b, hb, hbN⟩ := UpperTheory.exists_cocycle_extension_of_conjugation_invariant_restriction (l := l) (chRep T.χ2) (contAction_chRep cχ) H hD.isOpen
    (UpperTheory.V.Loc.finiteCocycles H.subtype (chRep (T.ch H hD.ηH 0 / T.ch H hD.ηH 2))) (z - z₀) hc (by
      intro s c' hc'
      let τ : H →* H := (MulAut.conjNormal s⁻¹ : MulAut H).toMonoidHom
      have hτ : ∀ g : H, ((τ g : H) : GQ l) = s⁻¹ * g * s := fun g => by simp [τ]
      have cτ : Continuous τ := by
        refine continuous_induced_rng.2 ?_
        have : (Subtype.val ∘ τ) = fun g : H => s⁻¹ * (g : GQ l) * s := funext hτ
        rw [this]
        fun_prop
      have hw : ∀ g : H, u s * GG.ofGL (ρ (τ g)) * (u s)⁻¹ = GG.ofGL (nE (c' g)) * u g := by
        intro g
        rw [fac, hτ, hc' g (τ g) (hτ g), chRep_apply, ← mul_assoc, conj_nE cu]
        simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      let ρ' : H →* GL (Fin 3) B :=
        { toFun := fun g => nE (c' g) * (u g).left
          map_one' := by
            have := congrArg SemidirectProduct.left (hw 1)
            simpa using this.symm
          map_mul' := fun g g' => by
            have e : GG.ofGL (nE (c' (g * g'))) * u (g * g' : H) =
                (GG.ofGL (nE (c' g)) * u g) * (GG.ofGL (nE (c' g')) * u g') := by
              rw [← hw, ← hw, ← hw]
              simp only [map_mul, mul_assoc, inv_mul_cancel_left]
            have := congrArg SemidirectProduct.left e
            simpa [r1 g g.2] using this }
      have hρ' : ∀ g : H, GG.ofGL (ρ' g) = GG.ofGL (nE (c' g)) * u g := fun g =>
        SemidirectProduct.ext (by simp [ρ']) (by simp [r1 g g.2])
      have cr' := UpperTheory.conjugate_restriction_open_normal H hD.isOpen ρ ρ' cρ s (u s) (fun g g' e => by
        have : g' = τ g := Subtype.ext (e.trans (hτ g).symm)
        rw [hρ', this, hw]) hcr
      have cc' : Continuous c' := by
        have : c' = fun g => (T.χ2 s : B) * (z - z₀) (τ g) := funext fun g => hc' g (τ g) (hτ g)
        rw [this]
        exact continuous_const.mul ((cz.sub cz₀).comp cτ)
      have := (diff (z₀ + c') ρ' (cz₀.add cc') (fun g => by
        have hm : ((u g).left : Matrix (Fin 3) (Fin 3) B) = _ := cu.mat g
        change ((nE (c' g) * (u g).left : GL (Fin 3) B) : Matrix (Fin 3) (Fin 3) B) = _
        rw [Units.val_mul, hm, nE_mul]
        rfl)).2.1 cr'
      convert this using 1
      abel)
  obtain ⟨u', cu'⟩ := UpperTheory.exists_unipotent_from_torus_coords T h hh β (γ + b) hβ.1.2 (gam_add gγ hb)
  refine ⟨γ + b, u', cγ.add hb.1, gam_add gγ hb, cu', ?_⟩
  have r2 : ∀ g ∈ H, (u' g).right = 1 := fun g hg => (cu'.right g).trans (hD.ηH g hg)
  have cb : Continuous b := hb.1
  rw [lcr_iff H u' r2]
  refine (diff (fun g : H => (γ + b) g + h * (β g).1 * (β g).2) (resH u' H r2) (by fun_prop)
    (fun g => cu'.mat g)).2.2 ?_
  convert hbN using 1
  funext g
  simp only [Pi.sub_apply, Pi.add_apply, hz₀]
  ring
private theorem triM_map {B B' : Type} [CommRing B] [CommRing B'] (p : B →+* B') (t : Fin 3 → Bˣ) (t' : Fin 3 → B'ˣ)
    (ht : ∀ i, p (t i) = t' i) (x y z : B) : (triM t x y z).map p = triM t' (p x) (p y) (p z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triM, ht]
private theorem gg_ext {B : Type} [CommRing B] {a b : GG 3 B} (h1 : a.mat = b.mat) (h2 : a.right = b.right) : a = b :=
  SemidirectProduct.ext (Units.ext h1) h2
private theorem lcr_map {l : ℕ} [Fact l.Prime] {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B]
    [TopologicalSpace B] [IsModuleTopology ℚ_[l] B] [IsTopologicalRing B]
    {B' : Type} [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B']
    [TopologicalSpace B'] [IsModuleTopology ℚ_[l] B'] [IsTopologicalRing B'] (p : B →ₐ[ℚ_[l]] B')
    (hp : Function.Surjective p) {H : Subgroup (GQ l)} (hH : IsOpen (H : Set (GQ l))) {u : GQ l →* GG 3 B}
    (cu : Continuous fun g => (u g).mat) (hu : LCr H u) : LCr H ((GG.map (p : B →+* B')).comp u) := by
  obtain ⟨ρ, hρ, hc⟩ := hu
  have cp : Continuous p := IsModuleTopology.continuous_of_linearMap p.toLinearMap
  have cρ : Continuous fun g => (ρ g : Matrix (Fin 3) (Fin 3) B) := by
    simp only [hρ]
    exact cu.comp continuous_subtype_val
  refine ⟨(Matrix.GeneralLinearGroup.map (p : B →+* B')).comp ρ, fun g => ?_, ?_⟩
  · rw [MonoidHom.comp_apply, hρ]
    rfl
  · refine ((isCrys_isDR_sub_quot H.subtype hH.isOpenEmbedding_subtypeVal _ _ (contAction_colRep cρ)
      (contAction_colRep (cρ.matrix_map cp)) (p.toLinearMap.compLeft (Fin 3)) (fun g x => ?_)).2 fun v => ?_).1 hc
    · funext i
      exact RingHom.map_mulVec (p : B →+* B') _ x i
    · exact ⟨fun i => (hp (v i)).choose, funext fun i => (hp (v i)).choose_spec⟩
private theorem triDat {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O)
    (E : Type) [Field E] [Algebra ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E]
    (hc : QCont l fun g => algebraMap O E (D.Ψ g)) :
    TriDat D.η ((Units.map (algebraMap O E : O →* E)).comp D.Ψ) D.HL D.e := by
  have hη : IsOpen (D.η.ker : Set (GQ l)) := by
    have : D.η.ker = GK D.Kv := Subgroup.ext fun g => D.η_ker g
    rw [this]
    haveI := D.Kv.2
    exact IntermediateField.fixingSubgroup_isOpen D.Kv.1
  have ho : IsOpen (D.HL : Set (GQ l)) := hη.inter D.τ_open
  refine ⟨inferInstanceAs (D.η.ker ⊓ D.τ.ker).Normal, ho, ?_, fun g hg => hg.1, D.η_unr, ?_, D.e_pos, fun g hg hi => ?_, hc⟩
  · haveI := Subgroup.quotient_finite_of_isOpen _ ho
    exact Subgroup.finiteIndex_of_finite_quotient
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    have : IsOpen {y : GQ l | g⁻¹ * y ∈ D.η.ker} := hη.preimage (by fun_prop)
    filter_upwards [this.mem_nhds (by simp)] with y hy
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hy
    exact hy.symm
  · have ht : D.τ g = 1 := hg.2
    rw [MonoidHom.comp_apply, D.Ψ_I g hi, ht, mul_one, map_pow]
    congr 1
    exact Units.ext (IsScalarTower.algebraMap_apply ℤ_[l] O E _).symm
end UpperTheory.V.Loc.TriangularDeformation
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
open UpperTheory.V.Loc.TriangularDeformation
namespace UpperTheory.V.Loc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (B' : Type) [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [Algebra O B'] [Algebra ℤ_[l] B'] [IsScalarTower ℤ_[l] O B'] [IsScalarTower ℤ_[l] ℚ_[l] B'] [Algebra E B'] [IsScalarTower O E B'] [IsScalarTower ℚ_[l] E B'] (π' : B' →ₐ[E] E) (hπ' : ∀ a, π' a = 0 → IsNilpotent a) (p : B →ₐ[E] B'), Function.Surjective p → π'.comp p = π → ∀ u' : GQ l →* GG 3 B', D.InDtri (π' : B' →+* E) u' → ∃ u : GQ l →* GG 3 B, D.InDtri (π : B →+* E) u ∧ (GG.map (p : B →+* B')).comp u = u' := by
  intro hP l _ O _ _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ B' _ _ _ _ _ _ _ _ _ _ π' hπ' p hp hpπ u' hu'
  letI : TopologicalSpace B := moduleTopology ℚ_[l] B
  haveI : IsModuleTopology ℚ_[l] B := ⟨rfl⟩
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℚ_[l] B
  letI : TopologicalSpace B' := moduleTopology ℚ_[l] B'
  haveI : IsModuleTopology ℚ_[l] B' := ⟨rfl⟩
  haveI : IsTopologicalRing B' := IsModuleTopology.isTopologicalRing ℚ_[l] B'
  letI : TopologicalSpace E := moduleTopology ℚ_[l] E
  haveI : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
  haveI : IsTopologicalRing E := IsModuleTopology.isTopologicalRing ℚ_[l] E
  have cp : Continuous p := IsModuleTopology.continuous_of_linearMap (p.restrictScalars ℚ_[l]).toLinearMap
  have cπ' : Continuous π' := IsModuleTopology.continuous_of_linearMap (π'.restrictScalars ℚ_[l]).toLinearMap
  have hππ : ∀ b, π' (p b) = π b := fun b => AlgHom.congr_fun hpπ b
  set Ψ : GQ l →* Eˣ := (Units.map (algebraMap O E : O →* E)).comp D.Ψ with hΨ
  have hpow : ∀ g i, algebraMap O E ((D.Ψ g ^ wt1 i : Oˣ) : O) = ((Ψ g ^ wt1 i : Eˣ) : E) := fun g i => by
    rw [hΨ, MonoidHom.comp_apply, ← map_zpow (Units.map (algebraMap O E : O →* E))]
    rfl
  have red' : ∀ g a b, π' ((u' g).mat a b) = if a = b then ((Ψ g ^ wt1 a : Eˣ) : E) else 0 := fun g a b => by
    have := congrFun (congrFun (congrArg GG.mat (DFunLike.congr_fun hu'.red g)) a) b
    refine this.trans ?_
    change algebraMap O E (Matrix.diagonal (fun i => ((D.Ψ g ^ wt1 i : Oˣ) : O)) a b) = _
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hpow g a
    · exact map_zero _
  have cu' : ∀ a b, Continuous fun g => (u' g).mat a b := hu'.cont
  have hD : TriDat D.η Ψ D.HL D.e := triDat D E (by
    have : (fun g => algebraMap O E (D.Ψ g)) = fun g => π' ((u' g).mat 0 0) := funext fun g => by
      rw [red', if_pos rfl, ← hpow]
      simp [wt1]
    rw [this]
    exact cπ'.comp (cu' 0 0))
  haveI := hD.normal
  set h : B := algebraMap E B 2⁻¹ with hh0
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  have hh : 2 * h = 1 := by
    rw [hh0, ← map_ofNat (algebraMap E B) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hh' : 2 * p h = 1 := by
    have := congrArg p hh
    rwa [map_mul, map_ofNat, map_one] at this
  obtain ⟨T', β', γ', c', zβ', gγ'⟩ := UpperTheory.exists_torus_coords_of_unipotent (p h) hh' u' hu'.mult hu'.tri
  have d' : ∀ g i, (T'.t g i : B') = (u' g).mat i i := fun g i => by
    rw [c'.mat]
    fin_cases i <;> rfl
  have ct' : ∀ i, Continuous fun g => (T'.t g i : B') := fun i => by
    simp only [d']
    exact cu' i i
  have hT' : T'.Good π' Ψ :=
    { cont := ct'
      cont_inv := fun i => UpperTheory.continuous_units_inv_of_continuous_coe_finite_Qp_algebra (l := l) (fun g => T'.t g i) (ct' i)
      ine := fun g hg i => by
        rw [d', triDiag D E B' π' hπ' u' hu' g hg i, IsScalarTower.algebraMap_apply O E B', ← hpow]
        rfl
      red := fun g i => by rw [d', red', if_pos rfl] }
  have e1 : ∀ g, (β' g).1 = (u' g).mat 0 1 * ((T'.t g 1)⁻¹ : B'ˣ) := fun g => by
    rw [c'.mat]
    simp [triM]
  have e2 : ∀ g, (β' g).2 = (u' g).mat 1 2 * ((T'.t g 2)⁻¹ : B'ˣ) := fun g => by
    rw [c'.mat]
    simp [triM]
  have e3 : ∀ g, γ' g = (u' g).mat 0 2 * ((T'.t g 2)⁻¹ : B'ˣ) - p h * (β' g).1 * (β' g).2 := fun g => by
    rw [c'.mat]
    simp [triM]
  have c1 : Continuous fun g => (β' g).1 := by
    simp only [e1]
    exact (cu' 0 1).mul (hT'.cont_inv 1)
  have c2 : Continuous fun g => (β' g).2 := by
    simp only [e2]
    exact (cu' 1 2).mul (hT'.cont_inv 2)
  have cβ' : Continuous β' := c1.prodMk c2
  have cγ' : Continuous γ' := by
    rw [funext e3]
    exact ((cu' 0 2).mul (hT'.cont_inv 2)).sub ((continuous_const.mul c1).mul c2)
  have β0' : ∀ g, π' (β' g).1 = 0 := fun g => by
    rw [e1, map_mul, red', if_neg (by decide), zero_mul]
  have fβ' : β' ∈ UpperTheory.V.Loc.finiteCocycles (MonoidHom.id (GQ l)) T'.M1 := by
    obtain ⟨ρ, hρ, hcr⟩ := hu'.cr
    refine (UpperTheory.mem_finiteCocycles_iff_restrict_subgroup_mem hD π' hπ' T' hT' β' ⟨cβ', zβ'⟩).2 ?_
    refine UpperTheory.isCrystalline_triangular_iff_of_charData D.HL.subtype hD.isOpen.isOpenEmbedding_subtypeVal π' hπ' (hT'.chars hD) _ _
      (fun g => γ' g + p h * (β' g).1 * (β' g).2) ρ (by fun_prop) (by fun_prop) (by fun_prop) (fun g => ?_) hcr
    rw [hρ]
    exact c'.mat g
  obtain ⟨T, hT, hTp⟩ := UpperTheory.exists_torus_lift_to_nilpotent_thickening hD π hπ π' hπ' p hp hpπ T' hT'
  obtain ⟨β, fβ, hβp⟩ := UpperTheory.torsionDatum_finiteCocycles_baseChange hP hD π hπ π' hπ' p hp T T' hT hT' hTp β' fβ'
  have cβ : Continuous β := fβ.1.1
  have β0 : ∀ g, π (β g).1 = 0 := fun g => by rw [← hππ, (hβp g).1, β0']
  obtain ⟨γ, u, cγ, gγ, cu, hu⟩ := gamCr hP hD π hπ T hT h hh β fβ β0
  have push : ∀ (γ : GQ l → B) (u : GQ l →* GG 3 B), T.Coord h β γ u →
      T'.Coord (p h) β' (fun g => p (γ g)) ((GG.map (p : B →+* B')).comp u) := fun γ u c =>
    ⟨fun g => c.right g, fun g => by
      rw [MonoidHom.comp_apply, GG.map_mat, c.mat, triM_map (p : B →+* B') _ _ (hTp g)]
      simp only [RingHom.coe_coe, map_add, map_mul, (hβp g).1, (hβp g).2]⟩
  have hq : ∀ g i j, p ((T.t g i / T.t g j : Bˣ) : B) = ((T'.t g i / T'.t g j : B'ˣ) : B') := fun g i j => by
    have : ∀ i, Units.map (p : B →* B') (T.t g i) = T'.t g i := fun i => Units.ext (hTp g i)
    rw [← this, ← this, ← _root_.map_div]
    rfl
  have gp : T'.IsGam (p h) β' (fun g => p (γ g)) := fun g g' => by
    simp only [gγ g g', omg, Tor.adjointSuperdiagRep_apply, Tor.χ2_apply]
    split_ifs <;> simp only [map_add, map_mul, map_sub, map_neg, map_intCast, hq, (hβp _).1, (hβp _).2]
  have cmat : ∀ (γ : GQ l → B) (u : GQ l →* GG 3 B), Continuous γ → T.Coord h β γ u →
      Continuous fun g => (u g).mat := fun γ u cγ c => by
    simp only [c.mat]
    exact continuous_triM hT.cont (by fun_prop) (by fun_prop) (by fun_prop)
  have hδ' := (gamDiff hP hD π' hπ' T' hT' (p h) β' (fun g => p (γ g)) γ' _ u' cβ' (cp.comp cγ) cγ' β0' gp gγ'
    (push γ u cu) c' (lcr_map (p.restrictScalars ℚ_[l]) hp hD.isOpen (cmat γ u cγ cu) hu)).1 hu'.cr
  obtain ⟨δ, fδ, hδp⟩ := UpperTheory.torsionDatum_finiteCocycles_compare hP hD π hπ π' hπ' p hp T T' hT hT' hTp _ hδ'
  have g2 := gam_add gγ fδ.1
  obtain ⟨v, cv⟩ := UpperTheory.exists_unipotent_from_torus_coords T h hh β (γ + δ) fβ.1.2 g2
  have c2 : Continuous (γ + δ) := cγ.add fδ.1.1
  have hv : (GG.map (p : B →+* B')).comp v = u' := by
    refine MonoidHom.ext fun g => gg_ext ?_ ?_
    · rw [(push _ v cv).mat, c'.mat]
      simp [hδp]
    · rw [(push _ v cv).right, c'.right]
  refine ⟨v, ⟨⟨cv.right, ?_, fun a b => (cmat _ v c2 cv).matrix_elem a b, ?_⟩, fun g a b hab => ?_⟩, hv⟩
  · rw [← hu'.red, ← hv]
    refine MonoidHom.ext fun g => gg_ext ?_ rfl
    ext a b
    exact (hππ _).symm
  · exact (gamDiff hP hD π hπ T hT h β γ (γ + δ) u v cβ cγ c2 β0 gγ g2 cu cv hu).2 (by simpa using fδ)
  · rw [cv.mat]
    revert hab
    fin_cases a <;> fin_cases b <;> simp [triM, wt, wt1]
end UpperTheory.V.Loc
