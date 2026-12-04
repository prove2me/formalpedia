-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.dual_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:46.675369+00:00
-- url     : https://prove2.me/submissions/dbc49e4f-a8d4-4916-9b64-6b7c6b9eaaa9

import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_38.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DimZ1fCrystallineDeformation
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
import Theorems.hex_e7.hex_4c.Thm_UpperTheory_V_Loc_OrdinaryDeformation_rz_eq
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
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
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_9a.hex_4d.Thm_UpperTheory_V_Loc_OrdinaryDeformation_congOne_iff
import Theorems.hex_24.hex_68.Thm_UpperTheory_V_Loc_OrdinaryDeformation_conjBy_inv_conjBy
import Theorems.hex_df.hex_f2.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_conj
import Theorems.hex_25.hex_02.Thm_UpperTheory_V_Loc_OrdinaryDeformation_qcont_map
import Theorems.hex_ad.hex_2a.Thm_UpperTheory_V_Loc_dim_Z1f_crystalline_deformation
import Theorems.hex_2d.hex_03.Thm_UpperTheory_V_Loc_dualCr
import Theorems.hex_b2.hex_fb.Thm_UpperTheory_V_U3_adRep_baseLift_apply
import Theorems.hex_09.hex_fc.Thm_UpperTheory_V_U3_exists_isCoc
import Theorems.hex_a9.hex_ca.Thm_UpperTheory_V_U3_isDeform_cob
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology TrivSqZeroExt
namespace UpperTheory.V.Loc.OrdinaryDeformation
section Alg
variable {G R S : Type} [Group G] [CommRing R] [CommRing S] {m : ℕ}
private theorem adFun_map (f : R →+* S) (x : GG m R) (X : Matrix (Fin m) (Fin m) R) :
    (x.adFun X).map f = (GG.map f x).adFun (X.map f) := by
  have h1 : (thetaLie X).map f = thetaLie (X.map f) := by
    unfold thetaLie
    rw [Matrix.map_neg _ (map_neg f), Matrix.map_mul, Matrix.map_mul, Jmat_map, Matrix.transpose_map]
  have h2 : (((GG.map f x).left⁻¹ : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) =
      ((x.left⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).map f := rfl
  unfold GG.adFun
  rw [Matrix.map_mul, Matrix.map_mul, h2, GG.map_mat, GG.map_right]
  split_ifs
  · rfl
  · rw [h1]
private theorem eps_smul (Z : Matrix (Fin m) (Fin m) (DualNumber R)) :
    (DualNumber.eps : DualNumber R) • Z = ep (Z.map (pr R)) := by
  ext a b <;> simp [ep]
private theorem inc_pr (Y : Matrix (Fin m) (Fin m) R) : (Y.map (inc R)).map (pr R) = Y := by
  ext a b; simp [algebraMap_eq_inl]
private theorem ep_eq (Y : Matrix (Fin m) (Fin m) R) : ep Y = (DualNumber.eps : DualNumber R) • Y.map (inc R) := by
  rw [eps_smul, inc_pr]
private theorem ep_mul (Y : Matrix (Fin m) (Fin m) R) (Z : Matrix (Fin m) (Fin m) (DualNumber R)) :
    ep Y * Z = ep (Y * Z.map (pr R)) := by
  rw [ep_eq, Matrix.smul_mul, eps_smul, Matrix.map_mul, inc_pr]
private theorem ad_ep (x : GG m (DualNumber R)) (Y : Matrix (Fin m) (Fin m) R) :
    GG.ad m _ x (ep Y) = ep ((GG.map (pr R) x).adFun Y) := by
  rw [ep_eq, map_smul, eps_smul, GG.ad_apply, adFun_map, inc_pr]
private theorem ep_add (X Y : Matrix (Fin m) (Fin m) R) : ep (X + Y) = ep X + ep Y := by
  ext a b <;> simp [ep]
private theorem ep_sub (X Y : Matrix (Fin m) (Fin m) R) : ep (X - Y) = ep X - ep Y := by
  ext a b <;> simp [ep]
private theorem ep_inj {X Y : Matrix (Fin m) (Fin m) R} (h : ep X = ep Y) : X = Y :=
  Matrix.ext fun a b => congrArg snd (congrFun (congrFun h a) b)
private theorem ep_pr (X : Matrix (Fin m) (Fin m) R) : (ep X).map (pr R) = 0 := by
  ext a b; simp [ep]
private theorem ker_sq : RingHom.ker (pr R) * RingHom.ker (pr R) = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => ?_)
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  ext <;> simp [hx', hy']
private theorem exists_coc (r : G →* GG m R) (r' : G →* GG m (DualNumber R)) (h : (GG.map (pr R)).comp r' = r) :
    ∃ γ : G → Matrix (Fin m) (Fin m) R, IsCoc r γ ∧
      ∀ g, (r' g).mat = (r g).mat.map (inc R) + ep (γ g * (r g).mat) := by
  have e : (Ideal.Quotient.mk (RingHom.ker (pr R))).comp ((inc R).comp (pr R)) = Ideal.Quotient.mk _ := by
    refine RingHom.ext fun x => Ideal.Quotient.eq.2 ?_
    simp [RingHom.mem_ker, algebraMap_eq_inl]
  obtain ⟨γ', h1, h2, h3⟩ := exists_isCoc (RingHom.ker (pr R)) ((GG.map (inc R)).comp r) r' ker_sq (by
    rw [← h]
    refine MonoidHom.ext fun g => ?_
    simp only [MonoidHom.comp_apply, GG.map_map]
    rw [← RingHom.comp_assoc, RingHom.comp_assoc _ _ (Ideal.Quotient.mk _), e])
  have h4 : ∀ g, γ' g = ep ((γ' g).map snd) := fun g => by
    ext a b
    · exact h1 g a b
    · rfl
  have h5 : ∀ g, GG.map (pr R) (GG.map (inc R) (r g)) = r g := fun g =>
    SemidirectProduct.ext (Units.ext (inc_pr _)) rfl
  refine ⟨fun g => (γ' g).map snd, fun g k => ep_inj ?_, fun g => ?_⟩
  · rw [ep_add, ← h4, ← h4, h2 g k, h4 k]
    congr 1
    refine (ad_ep _ _).trans ?_
    rw [MonoidHom.comp_apply, h5]
    rfl
  · have e2 := ep_mul ((γ' g).map snd) (((GG.map (inc R)).comp r) g).mat
    rw [← h4, MonoidHom.comp_apply, GG.map_mat, inc_pr] at e2
    rw [(h3 g).2, Matrix.add_mul, Matrix.one_mul, MonoidHom.comp_apply, GG.map_mat, e2]
private theorem exists_conj (r : G →* GG m R) (r' : G →* GG m (DualNumber R)) (h : (GG.map (pr R)).comp r' = r)
    (γ : G → Matrix (Fin m) (Fin m) R) (hγ : ∀ g, (r' g).mat = (r g).mat.map (inc R) + ep (γ g * (r g).mat))
    (X : Matrix (Fin m) (Fin m) R) :
    ∃ n : GL (Fin m) (DualNumber R), Matrix.GeneralLinearGroup.map (pr R) n = 1 ∧
      ((n⁻¹ : GL (Fin m) (DualNumber R)) : Matrix (Fin m) (Fin m) (DualNumber R)) - 1 = -ep X ∧
      ∀ g, (conjBy n r' g).mat = (r g).mat.map (inc R) + ep ((γ g + (X - adRep r g X)) * (r g).mat) := by
  obtain ⟨n, hn, hd⟩ := isDeform_cob (RingHom.ker (pr R)) r' (ep X) ker_sq (fun a b => rfl)
  have hg : ∀ g, GG.map (pr R) (r' g) = r g := fun g => DFunLike.congr_fun h g
  refine ⟨n, Units.ext ?_, ?_, fun g => ?_⟩
  · change (n : Matrix (Fin m) (Fin m) (DualNumber R)).map (pr R) = 1
    rw [hn, Matrix.map_add _ (map_add _), ep_pr, add_zero, Matrix.map_one _ (map_zero _) (map_one _)]
  · have h0 : ep X * ep X = 0 := by
      rw [ep_mul, ep_pr, Matrix.mul_zero]
      ext a b <;> simp [ep]
    have : ((n⁻¹ : GL (Fin m) (DualNumber R)) : Matrix (Fin m) (Fin m) (DualNumber R)) = 1 - ep X := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hn, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h0]
      simp
    rw [this]
    abel
  · have e : cob r' (ep X) g = ep (X - adRep r g X) := by
      rw [ep_sub, cob]
      congr 1
      refine (ad_ep _ _).trans ?_
      rw [hg]
      rfl
    rw [(hd g).2, e, Matrix.add_mul, Matrix.one_mul, ep_mul, ← GG.map_mat, hg, hγ g, Matrix.add_mul (γ g), ep_add,
      add_assoc]
end Alg
end UpperTheory.V.Loc.OrdinaryDeformation
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology TrivSqZeroExt
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (hP : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E]
    [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E]
    (r' : GQ l →* GG 3 (DualNumber E)) (hr : D.InDcr (fstHom E E E : DualNumber E →+* E) r') :
    D.InDord (fstHom E E E : DualNumber E →+* E) r' := by
  haveI : Module.Finite ℚ_[l] (DualNumber E) := inferInstanceAs (Module.Finite ℚ_[l] (E × E))
  obtain ⟨γ, hc, hγ⟩ := exists_coc _ r' hr.red
  have c1 : ∀ a b, QCont l fun g => ((r' g).mat a b).fst := fun a b =>
    qcont_map (LinearMap.fst ℚ_[l] E E) (hr.cont a b)
  have c2 : ∀ a b, QCont l fun g => ((r' g).mat a b).snd := fun a b =>
    qcont_map (LinearMap.snd ℚ_[l] E E) (hr.cont a b)
  have hd : DualDef (D.rz E) γ r' := fun g => ⟨hr.mult g, fun a b => by
    rw [hγ g]
    ext <;> simp [ep, algebraMap_eq_inl]⟩
  obtain ⟨X, hX, hX'⟩ : ∃ X : Matrix (Fin 3) (Fin 3) E, (∀ a b, 0 ≤ wt a b → X a b = 0) ∧
      ∀ g a b, wt a b < 0 → (γ g + (X - adRep (D.rz E) g X)) a b = 0 := by
    letI : TopologicalSpace E := moduleTopology ℚ_[l] E
    haveI : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
    haveI : IsTopologicalRing E := IsModuleTopology.isTopologicalRing ℚ_[l] E
    have d1 : Continuous fun g => (D.rz E g).mat := continuous_matrix fun a b => by
      have := c1 a b
      simp only [fun g => (hd g).2 a b] at this
      exact this
    have d2 : Continuous fun g => γ g * (D.rz E g).mat := continuous_matrix fun a b => by
      have := c2 a b
      simp only [fun g => (hd g).2 a b] at this
      exact this
    have d3 : Continuous γ := by
      have e : γ = fun g => γ g * (D.rz E g).mat * (D.rz E g⁻¹).mat := by
        funext g
        rw [Matrix.mul_assoc, rz_eq, GG.mat, GG.mat, unitaryThreeReflection_left, unitaryThreeReflection_left, ← Units.val_mul, ← map_mul, ← map_mul,
          mul_inv_cancel, map_one, map_one, Units.val_one, Matrix.mul_one]
      rw [e]
      exact d2.mul (d1.comp continuous_inv)
    have hf := ((dualCr D E (D.rz E) (fun _ => rfl) d1 γ ⟨d3, hc⟩ r' hd).1 hr.cr).2
    have key : ∀ j < (0 : ℤ), ∃ Y : Matrix (Fin 3) (Fin 3) E, ∀ g a b, wt a b = j →
        γ g a b = (adRep (D.rz E) g Y - Y) a b := fun j hj => by
      obtain ⟨-, -, h1, h2⟩ := dim_Z1f_crystalline_deformation hP D E j
      have h3 := h1 γ hf
      obtain ⟨Y, hY⟩ := (mem_coboundaries1 _ _).1 (((h2 _ h3.1 fun g a b h => if_neg h).1 hj).1 h3)
      refine ⟨Y, fun g a b h => ?_⟩
      rw [← hY g, Matrix.of_apply, if_pos h]
    choose Y hY using key
    refine ⟨Matrix.of fun a b => if h : wt a b < 0 then Y _ h a b else 0, fun a b h => dif_neg (not_lt.2 h),
      fun g a b h => ?_⟩
    have hw : wt b.rev a.rev = wt a b := by fin_cases a <;> fin_cases b <;> rfl
    have e : ∀ j (hj : j < 0), j = wt a b → Y j hj = Y _ h := by
      rintro j hj rfl; rfl
    rw [Matrix.add_apply, hY _ h g a b rfl, Matrix.sub_apply, Matrix.sub_apply, rz_eq, adRep_baseLift_apply, adRep_baseLift_apply,
      Matrix.of_apply, Matrix.of_apply, dif_pos h, dif_pos (hw ▸ h), e _ _ hw]
    ring
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_conj _ r' hr.red γ hγ X
  refine ⟨conjBy n r', n⁻¹, ⟨dcr_conj hr n hn1, fun g a b h => ?_⟩, (congOne_iff _ _).2 (by rw [map_inv, hn1, inv_one]),
    fun a b h => ?_, (conjBy_inv_conjBy n r').symm⟩
  · have hab : a ≠ b := by
      rintro rfl
      simp [wt] at h
    have h0 := hX' g a b h
    rw [hn3 g]
    generalize γ g + (X - adRep (D.rz E) g X) = Z at h0
    rw [rz_eq, GG.mat, unitaryThreeReflection_left, tor_val]
    simp [ep, Matrix.mul_diagonal, h0, Matrix.diagonal_apply_ne _ hab]
  · rw [hn2]
    simp [ep, hX a b h]
end UpperTheory.V.Loc.OrdinaryDeformation
