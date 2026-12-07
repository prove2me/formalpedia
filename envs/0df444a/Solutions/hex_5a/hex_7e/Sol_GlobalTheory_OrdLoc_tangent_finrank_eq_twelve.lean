-- Prove2me | solution 1 for GlobalTheory.OrdLoc.tangent_finrank_eq_twelve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:02.029831+00:00
-- url     : https://prove2.me/submissions/c57bfb24-1c99-4cf5-8c0b-2cb707cd41d5

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_52.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FinrankLocalCocyclesAdjointUnitaryThreeEqTwelve
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_0a.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_EntInMulRight
import Definitions.hex_4b.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealTangentFinrankEqTwelve
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_d3.hex_bf.Thm_GlobalTheory_OrdLoc_CriticalPoints_push_base
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_T_saturatedOrdinaryIdeal_cuts_out_crystalline_locus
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
import Theorems.hex_2d.hex_03.Thm_UpperTheory_V_Loc_dualCr
import Theorems.hex_e9.hex_f4.Thm_UpperTheory_V_Loc_isType_and_isLocallyCrystalline_rz
import Theorems.hex_d6.hex_69.Thm_UpperTheory_V_Loc_ptCont
import Theorems.hex_4b.hex_7a.Thm_UpperTheory_V_Loc_unramified_lift_deformation
import Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult
import Theorems.hex_09.hex_fc.Thm_UpperTheory_V_U3_exists_isCoc
import Theorems.hex_6c.hex_06.Thm_UpperTheory_V_U3_exists_isDeform
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_36.hex_a8.Thm_UpperTheory_finrank_local_cocycles_adjoint_unitaryThree_eq_twelve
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc.TangentDual
section Dual
variable {G E : Type} [Group G] [CommRing E]
private theorem mul_mR (A X : Matrix (Fin 3) (Fin 3) E) :
    A.map (algebraMap E (DualNumber E)) * mR X = mR (A * X) := by
  ext a b <;> simp [mR, Matrix.mul_apply, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
private theorem mR_mul (A X : Matrix (Fin 3) (Fin 3) E) :
    mR X * A.map (algebraMap E (DualNumber E)) = mR (X * A) := by
  ext a b <;> simp [mR, Matrix.mul_apply, Fin.sum_univ_three, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
private theorem mR_add (X Y : Matrix (Fin 3) (Fin 3) E) : mR (X + Y) = mR X + mR Y := by
  ext a b <;> simp [mR]
private theorem mR_inj {X Y : Matrix (Fin 3) (Fin 3) E} (h : mR X = mR Y) : X = Y := by
  ext a b
  exact congrArg TrivSqZeroExt.snd (congrFun (congrFun h a) b)
private theorem theta_mR (X : Matrix (Fin 3) (Fin 3) E) : thetaLie (mR X) = mR (thetaLie X) := by
  have h : (mR X).transpose = mR X.transpose := rfl
  unfold thetaLie
  rw [h, ← Jmat_map (algebraMap E (DualNumber E)), mul_mR, mR_mul]
  ext a b <;> simp [mR]
private theorem ad_mR (r : G →* GG 3 E) (g : G) (X : Matrix (Fin 3) (Fin 3) E) :
    adRep ((GG.map (algebraMap E (DualNumber E))).comp r) g (mR X) = mR (adRep r g X) := by
  show (GG.map (algebraMap E (DualNumber E)) (r g)).adFun (mR X) = mR ((r g).adFun X)
  unfold GG.adFun
  rw [← mR_mul, ← mul_mR, GG.map_right, GG.map_mat]
  congr 2
  split_ifs
  · rfl
  · exact theta_mR X
private theorem sq_ker : RingHom.ker (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E) *
    RingHom.ker (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E) = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  have ha' : a.fst = 0 := ha
  have hb' : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext <;> simp [ha', hb']
private theorem dualDef_of (r : G →* GG 3 E) (γ : G → Matrix (Fin 3) (Fin 3) E) (r' : G →* GG 3 (DualNumber E))
    (h : IsDeform ((GG.map (algebraMap E (DualNumber E))).comp r) (fun g => mR (γ g)) r') : DualDef r γ r' := by
  intro g
  refine ⟨(h g).1, fun a b => ?_⟩
  rw [(h g).2, MonoidHom.comp_apply, GG.map_mat, Matrix.add_mul, Matrix.one_mul, mR_mul]
  ext <;> simp [mR, TrivSqZeroExt.algebraMap_eq_inl]
private theorem dualEx (r : G →* GG 3 E) (γ : G → Matrix (Fin 3) (Fin 3) E) (hγ : IsCoc r γ) :
    ∃ r', DualDef r γ r' := by
  obtain ⟨r', h⟩ := exists_isDeform (RingHom.ker (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E))
    ((GG.map (algebraMap E (DualNumber E))).comp r) (fun g => mR (γ g)) sq_ker (fun g a b => rfl)
    (fun g h => by simp only [hγ g h, mR_add, ad_mR])
  exact ⟨r', dualDef_of r γ r' h⟩
private theorem dualCoc (r : G →* GG 3 E) (r' : G →* GG 3 (DualNumber E))
    (h : (GG.map (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E)).comp r' = r) :
    ∃ γ, IsCoc r γ ∧ DualDef r γ r' := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_isCoc (RingHom.ker (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E))
    ((GG.map (algebraMap E (DualNumber E))).comp r) r' sq_ker (by
      subst h
      refine MonoidHom.ext fun g => SemidirectProduct.ext (Units.ext ?_) rfl
      ext a b
      refine Ideal.Quotient.eq.2 ?_
      show TrivSqZeroExt.fst ((r' g).mat a b - algebraMap E (DualNumber E) ((r' g).mat a b).fst) = 0
      simp [TrivSqZeroExt.algebraMap_eq_inl])
  have e : γ = fun g => mR ((γ g).map TrivSqZeroExt.snd) := by
    funext g
    ext a b
    · exact h1 g a b
    · rfl
  refine ⟨fun g => (γ g).map TrivSqZeroExt.snd, fun g h => mR_inj ?_, dualDef_of _ _ _ (e ▸ h3)⟩
  rw [mR_add, ← ad_mR, ← congrFun e, ← congrFun e, ← congrFun e]
  exact h2 g h
end Dual
section Main
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)
  (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E]
  [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E]
  (x : U.R →ₐ[O] O) (hx : IsBase D.η D.Ψ U.r.hom x)
  (hPC : GlobalTheory.OrdLoc.PtsCr D U (GlobalTheory.OrdLoc.IY D U)) (hCP : GlobalTheory.OrdLoc.CrPts D U (GlobalTheory.OrdLoc.IY D U))
include hx in
private theorem push_base : push ((Algebra.ofId O E).comp x) U.r.hom = D.rz E := by
  unfold Dat3.rz
  rw [← (show push x U.r.hom = r0 D.η D.Ψ from hx)]
  rfl
section Pro
variable {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B]
  [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B]
private theorem push_cont (f : U.R →ₐ[O] B) (a b : Fin 3) : QCont l fun g => (push f U.r.hom g).mat a b :=
  (ptCont U.R B f).1 _ _ (U.r.cont a b)
variable [Algebra E B] [IsScalarTower O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E)
include hx in
private theorem push_red (f : U.R →ₐ[O] B) (hf : ∀ a, π (f a) = algebraMap O E (x a)) :
    (GG.map (π : B →+* E)).comp (push f U.r.hom) = D.rz E := by
  rw [← push_base D U E x hx]
  refine MonoidHom.ext fun g => SemidirectProduct.ext (Units.ext ?_) rfl
  ext a b
  exact hf _
include hx hPC in
private theorem inDcr_push (f : U.R →ₐ[O] B) (hf : ∀ a, π (f a) = algebraMap O E (x a))
    (hI : GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker f) : D.InDcr (π : B →+* E) (push f U.r.hom) where
  mult := U.r.hasMult
  red := push_red D U E x hx π f hf
  cont := push_cont D U f
  cr := hPC B f hI
variable (hπ : ∀ a, π a = 0 → IsNilpotent a)
include hx hπ in
private theorem push_inj (f f' : U.R →ₐ[O] B) (hf : ∀ a, π (f a) = algebraMap O E (x a))
    (h : push f' U.r.hom = push f U.r.hom) : f' = f :=
  (unramified_lift_deformation D U E B π hπ ((Algebra.ofId O E).comp x) (push f U.r.hom) U.r.hasMult
    ((push_red D U E x hx π f hf).trans (push_base D U E x hx).symm) (push_cont D U f)).unique h rfl
include hx hCP hπ in
private theorem exists_push (r : GQ l →* GG 3 B) (hr : D.InDcr (π : B →+* E) r) :
    ∃ f : U.R →ₐ[O] B, push f U.r.hom = r ∧ GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker f ∧ ∀ a, π (f a) = algebraMap O E (x a) := by
  obtain ⟨f, hf, -⟩ := unramified_lift_deformation D U E B π hπ ((Algebra.ofId O E).comp x) r hr.mult
    (hr.red.trans (push_base D U E x hx).symm) hr.cont
  refine ⟨f, hf, hCP E B π hπ f (hf ▸ hr), fun a => ?_⟩
  have h := push_inj D U E x hx (AlgHom.id E E) (fun a h => by rw [show a = 0 from h]; exact IsNilpotent.zero)
    ((Algebra.ofId O E).comp x) ((π.restrictScalars O).comp f) (fun _ => rfl) (by
      rw [push_base D U E x hx, ← hr.red, ← hf]
      rfl)
  exact DFunLike.congr_fun h a
end Pro
include hx hCP in
private theorem le_ker [IsFractionRing O E] : GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker x := fun a ha => by
  have hd : D.InDcr ((AlgHom.id E E : E →ₐ[E] E) : E →+* E) (push ((Algebra.ofId O E).comp x) U.r.hom) :=
    { mult := U.r.hasMult
      red := push_red D U E x hx (AlgHom.id E E) ((Algebra.ofId O E).comp x) (fun _ => rfl)
      cont := push_cont D U _
      cr := by rw [push_base D U E x hx]; exact (isType_and_isLocallyCrystalline_rz D E).2 }
  have h := hCP E E (AlgHom.id E E) (fun a h => by rw [show a = 0 from h]; exact IsNilpotent.zero)
    ((Algebra.ofId O E).comp x) hd ha
  exact IsFractionRing.injective O E (h.trans (map_zero _).symm)
private theorem cochain_mul (δ : U.R →ₗ[O] E) (g : GQ l) :
    cochain D U E δ g * (D.rz E g).mat = (U.r.hom g).mat.map δ :=
  Units.inv_mul_cancel_right _ _
private theorem cochain_eq (δ : U.R →ₗ[O] E) (γ : GQ l → Matrix (Fin 3) (Fin 3) E)
    (h : ∀ g, γ g * (D.rz E g).mat = (U.r.hom g).mat.map δ) : cochain D U E δ = γ := by
  funext g
  exact (Units.mul_left_inj (D.rz E g).left).1 ((cochain_mul D U E δ g).trans (h g).symm)
private theorem nil_fst (a : DualNumber E) (h : TrivSqZeroExt.fstHom E E E a = 0) : IsNilpotent a :=
  TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (by rw [show a.fst = 0 from h]; exact IsNilpotent.zero)
variable [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E]
private theorem qcont_iff {X : Type} [TopologicalSpace X] (f : X → E) : QCont l f ↔ Continuous f := by
  unfold QCont
  rw [← eq_moduleTopology ℚ_[l] E]
private theorem qcont_dual {X : Type} [TopologicalSpace X] (f : X → DualNumber E) :
    QCont l f ↔ Continuous (fun g => (f g).fst) ∧ Continuous fun g => (f g).snd := by
  have h : QCont l f ↔ @Continuous X (E × E) _ (moduleTopology ℚ_[l] (E × E)) f := Iff.rfl
  rw [h, ← eq_moduleTopology ℚ_[l] (E × E)]
  exact continuous_prodMk
include hx in
private theorem rz_cont : Continuous fun g => (D.rz E g).mat := by
  rw [← push_base D U E x hx]
  exact continuous_matrix fun a b => (qcont_iff E _).1 (push_cont D U _ a b)
include hx in
private theorem rz_inv_cont :
    Continuous fun g => (((D.rz E g).left⁻¹ : GL (Fin 3) E) : Matrix (Fin 3) (Fin 3) E) := by
  have h : ∀ g, (D.rz E g).left⁻¹ = (D.rz E g⁻¹).left := fun g => by
    show (Matrix.GeneralLinearGroup.map (algebraMap O E) (tor O (D.Ψ g)))⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap O E) (tor O (D.Ψ g⁻¹))
    simp only [map_inv]
  simp only [h]
  exact (rz_cont D U E x hx).comp continuous_inv
include hx hPC hCP in
private theorem tangent (T : Submodule E (U.R →ₗ[O] E))
    (hT : ∀ δ, δ ∈ T ↔ (∀ a b, δ (a * b) = algebraMap O E (x a) * δ b + algebraMap O E (x b) * δ a) ∧
      ∀ a ∈ GlobalTheory.OrdLoc.IY D U, δ a = 0) (hle : GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker x) :
    finrank E ↥T = finrank E ↥(finiteCocycles (MonoidHom.id _) (adRep (D.rz E))) := by
  have hm : HasMult D.η (D.rz E) := fun _ => rfl
  have hinj : Function.Injective ((cochain D U E).domRestrict T) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨δ, hδ⟩ h0
    have h1 : ∀ g, (U.r.hom g).mat.map δ = 0 := fun g => by
      rw [← cochain_mul, show cochain D U E δ = 0 from h0, Pi.zero_apply, Matrix.zero_mul]
    have h2 := push_inj D U E x hx (TrivSqZeroExt.fstHom E E E) (nil_fst E)
      (dualPt x (0 : U.R →ₗ[O] E) (by simp)) (dualPt x δ ((hT δ).1 hδ).1) (fun _ => rfl) (by
        refine MonoidHom.ext fun g => SemidirectProduct.ext (Units.ext ?_) rfl
        ext a b
        · rfl
        · exact congrFun (congrFun (h1 g) a) b)
    exact Subtype.ext (LinearMap.ext fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h2 a))
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]
  refine congrArg (fun S : Submodule E (GQ l → Matrix (Fin 3) (Fin 3) E) => finrank E ↥S) ?_
  refine le_antisymm ?_ fun γ hγ => ?_
  · rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨h1, h2⟩ := (hT δ).1 hδ
    have hF := inDcr_push D U E x hx hPC (TrivSqZeroExt.fstHom E E E) (dualPt x δ h1) (fun _ => rfl)
      (fun a ha => TrivSqZeroExt.ext (by
        show algebraMap O E (x a) = 0
        rw [show x a = 0 from hle ha, map_zero]) (h2 a ha))
    obtain ⟨γ, hγ, hd⟩ := dualCoc _ _ hF.red
    have e : cochain D U E δ = γ := cochain_eq D U E δ γ fun g => by
      ext a b
      exact (congrArg TrivSqZeroExt.snd ((hd g).2 a b)).symm
    have hc : Continuous (cochain D U E δ) := continuous_pi_iff.2 <| continuous_pi_iff.1 <|
      (continuous_matrix fun a b => ((qcont_dual E _).1 (hF.cont a b)).2).matrix_mul (rz_inv_cont D U E x hx)
    rw [e] at hc ⊢
    exact ((dualCr D E _ hm (rz_cont D U E x hx) γ ⟨hc, hγ⟩ _ hd).1 hF.cr).2
  · obtain ⟨r', hd⟩ := dualEx (D.rz E) γ hγ.1.2
    have hr' : D.InDcr (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E) r' :=
      { mult := fun g => (hd g).1
        red := by
          refine MonoidHom.ext fun g => SemidirectProduct.ext (Units.ext ?_) (hd g).1
          ext a b
          exact congrArg TrivSqZeroExt.fst ((hd g).2 a b)
        cont := fun a b => by
          rw [qcont_dual]
          simp only [fun g => (hd g).2 a b]
          exact ⟨(rz_cont D U E x hx).matrix_elem a b, (hγ.1.1.matrix_mul (rz_cont D U E x hx)).matrix_elem a b⟩
        cr := (dualCr D E _ hm (rz_cont D U E x hx) γ hγ.1 _ hd).2 ⟨(isType_and_isLocallyCrystalline_rz D E).2, hγ⟩ }
    obtain ⟨F, hF, hFI, hFx⟩ := exists_push D U E x hx hCP (TrivSqZeroExt.fstHom E E E) (nil_fst E) r' hr'
    refine ⟨(TrivSqZeroExt.sndHom E E).restrictScalars O ∘ₗ F.toLinearMap, (hT _).2 ⟨fun a b => ?_, fun a ha => ?_⟩,
      cochain_eq D U E _ γ fun g => ?_⟩
    · show (F (a * b)).snd = _ * (F b).snd + _ * (F a).snd
      rw [← hFx, ← hFx, map_mul]
      simp [mul_comm]
    · show (F a).snd = 0
      rw [show F a = 0 from hFI ha]
      rfl
    · ext a b
      subst hF
      exact (congrArg TrivSqZeroExt.snd ((hd g).2 a b)).symm
end Main
end GlobalTheory.OrdLoc.TangentDual
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (x : U.R →ₐ[O] O), IsBase D.η D.Ψ U.r.hom x → ∀ T : Submodule E (U.R →ₗ[O] E), (∀ δ, δ ∈ T ↔ (∀ a b, δ (a * b) = algebraMap O E (x a) * δ b + algebraMap O E (x b) * δ a) ∧ ∀ a ∈ GlobalTheory.OrdLoc.IY D U, δ a = 0) → finrank E ↥T = 12 := by
  intro hL l _ O _ _ _ _ _ _ _ D U E _ _ _ _ _ _ _ _ x hx T hT
  obtain ⟨hPC, hCP⟩ := GlobalTheory.T.saturatedOrdinaryIdeal_cuts_out_crystalline_locus hL D U
  letI : TopologicalSpace E := moduleTopology ℚ_[l] E
  haveI : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
  haveI : IsTopologicalRing E := IsModuleTopology.isTopologicalRing ℚ_[l] E
  rw [GlobalTheory.OrdLoc.TangentDual.tangent D U E x hx hPC hCP T hT (GlobalTheory.OrdLoc.TangentDual.le_ker D U E x hx hCP),
    UpperTheory.finrank_local_cocycles_adjoint_unitaryThree_eq_twelve hL D E]
end GlobalTheory.OrdLoc
