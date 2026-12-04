-- Prove2me | solution 1 for UpperTheory.V.Loc.ordEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:43:18.280104+00:00
-- url     : https://prove2.me/submissions/520e3ac2-ffd6-4275-ac73-5f5ba95a38c6

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriLift
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsEps
import Theorems.hex_3d.hex_7a.Thm_Formalism_FN_WDiv_exists_eps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_MemLoc_PdModP_exists_eps
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_MemLoc_PhiInj_exists_eps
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
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps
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
import Theorems.hex_83.hex_ac.Thm_UpperTheory_Reformulated_B_SignActionTheta_map_conjBy
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_9a.hex_4d.Thm_UpperTheory_V_Loc_OrdinaryDeformation_congOne_iff
import Theorems.hex_bd.hex_e7.Thm_UpperTheory_V_Loc_OrdinaryDeformation_conjBy_one
import Theorems.hex_df.hex_f2.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_conj
import Theorems.hex_3b.hex_04.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_map
import Theorems.hex_db.hex_fc.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_of_dord
import Theorems.hex_1b.hex_d9.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_pair
import Theorems.hex_36.hex_16.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dord_map
import Theorems.hex_8b.hex_47.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dual_ord
import Theorems.hex_ee.hex_13.Thm_UpperTheory_V_Loc_OrdinaryDeformation_gg_ext
import Theorems.hex_ff.hex_87.Thm_UpperTheory_V_Loc_OrdinaryDeformation_glue_GL
import Theorems.hex_2a.hex_43.Thm_UpperTheory_V_Loc_OrdinaryDeformation_glue_hom
import Theorems.hex_19.hex_be.Thm_UpperTheory_V_Loc_OrdinaryDeformation_lift_lower
import Theorems.hex_0a.hex_b1.Thm_UpperTheory_V_Loc_OrdinaryDeformation_map_conjBy
import Theorems.hex_97.hex_7d.Thm_UpperTheory_V_Loc_OrdinaryDeformation_map_sub_one
import Theorems.hex_e7.hex_4c.Thm_UpperTheory_V_Loc_OrdinaryDeformation_rz_eq
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_9b.hex_f4.Thm_UpperTheory_V_Loc_triLift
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
open UpperTheory.V.Loc.OrdinaryDeformation TrivSqZeroExt
section Fibre
variable {E B : Type} [Field E] [CommRing B] [Algebra E B] (π : B →ₐ[E] E)
private theorem exists_eps [IsNoetherianRing B] (hπ : ∀ a, π a = 0 → IsNilpotent a) (x : B) (hx : π x = 0)
    (hx0 : x ≠ 0) : ∃ ε : B, ε ≠ 0 ∧ π ε = 0 ∧ ∀ b, b * ε = π b • ε := by
  classical
  have hn : ∃ k, RingHom.ker π ^ (k + 1) = ⊥ := by
    obtain ⟨k, hk⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian (RingHom.ker π))).2
      fun a ha => hπ a ha
    exact ⟨k, by rw [pow_succ, hk]; simp⟩
  have h1 := Nat.find_spec hn
  have h2 : Nat.find hn ≠ 0 := fun h => by
    rw [h, zero_add, pow_one] at h1
    exact hx0 (Ideal.mem_bot.1 (h1 ▸ (hx : x ∈ RingHom.ker π)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
  obtain ⟨ε, h3, h4⟩ := (Submodule.ne_bot_iff _).1 (Nat.find_min hn (hk ▸ Nat.lt_succ_self k))
  refine ⟨ε, h4, Ideal.pow_le_self k.succ_ne_zero h3, fun b => ?_⟩
  have h5 : ε * (b - algebraMap E B (π b)) ∈ RingHom.ker π ^ (k + 1 + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul h3 (by simp [RingHom.mem_ker])
  rw [hk] at h1
  rw [h1, Ideal.mem_bot] at h5
  rw [Algebra.smul_def]
  linear_combination h5
end Fibre
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
open UpperTheory.V.Loc.OrdinaryDeformation TrivSqZeroExt
namespace UpperTheory.V.Loc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (r : GQ l →* GG 3 B), D.InDcr (π : B →+* E) r ↔ D.InDord (π : B →+* E) r := by
  intro hP l _ O _ _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ r
  refine ⟨fun hr => ?_, dcr_of_dord⟩
  induction hn : finrank ℚ_[l] B using Nat.strong_induction_on generalizing B with
  | _ N ih =>
  by_cases hinj : ∀ x, π x = 0 → x = 0
  · refine ⟨r, 1, ⟨hr, fun g a b h => hinj _ ?_⟩, (congOne_iff _ _).2 (map_one _), fun a b _ => by simp,
      (conjBy_one r).symm⟩
    have hab : a ≠ b := by
      rintro rfl
      simp [wt] at h
    change (((GG.map (π : B →+* E)).comp r) g).mat a b = 0
    rw [hr.red, rz_eq, GG.mat, unitaryThreeReflection_left, tor_val, Matrix.diagonal_apply_ne _ hab]
  push Not at hinj
  obtain ⟨x, hx, hx0⟩ := hinj
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite ℚ_[l] B
  obtain ⟨ε, hε0, h0, hε⟩ := exists_eps π hπ x hx hx0
  let I : Ideal B := Ideal.span {ε}
  let q : B →ₐ[E] B ⧸ I := Ideal.Quotient.mkₐ E I
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective E I
  let π' : (B ⧸ I) →ₐ[E] E := Ideal.Quotient.liftₐ I π fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, h0, mul_zero]
  have hπq : π'.comp q = π := AlgHom.ext fun _ => rfl
  have hπ' : ∀ a, π' a = 0 → IsNilpotent a := fun a ha => by
    obtain ⟨b, rfl⟩ := hq a
    exact (hπ b ha).map q
  have hlt : finrank ℚ_[l] (B ⧸ I) < N := by
    rw [← hn, ← (q.restrictScalars ℚ_[l]).toLinearMap.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 hq, finrank_top]
    refine Nat.lt_add_of_pos_right (Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨ε, ?_⟩, fun h => hε0 (congrArg Subtype.val h)⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ε)
  have hr' := dcr_map (q.restrictScalars ℚ_[l]) hq (π' := (π' : (B ⧸ I) →+* E)) (RingHom.ext fun _ => rfl) hr
  obtain ⟨u', n', hu', hn1', hn2', e'⟩ := ih _ hlt (B ⧸ I) π' hπ' _ hr' rfl
  obtain ⟨u₁, hu₁, rfl⟩ := triLift hP D E B π hπ (B ⧸ I) π' hπ' q hq hπq u' hu'
  obtain ⟨n₁, hn₁, rfl⟩ := lift_lower (q : B →+* B ⧸ I) hq n' hn2'
  have hc₁ : Matrix.GeneralLinearGroup.map (π : B →+* E) n₁ = 1 := ((congOne_iff _ _).1 hn1' :)
  have hr₁ := dcr_conj hu₁.toInDcrAt n₁ hc₁
  haveI : Module.Finite ℚ_[l] (DualNumber E) := inferInstanceAs (Module.Finite ℚ_[l] (E × E))
  haveI : Module.Finite ℚ_[l] (fib π) :=
    Module.Finite.of_injective ((fib π).val.restrictScalars ℚ_[l]).toLinearMap Subtype.val_injective
  let f₁ : fib π →ₐ[ℚ_[l]] B := (p1 π).restrictScalars ℚ_[l]
  let f₂ : fib π →ₐ[ℚ_[l]] DualNumber E := (p2 π).restrictScalars ℚ_[l]
  let f₃ : fib π →ₐ[ℚ_[l]] B := (p3 π ε h0 hε).restrictScalars ℚ_[l]
  have i12 : ∀ c c', f₁ c = f₁ c' → f₂ c = f₂ c' → c = c' := fun c c' h h' => Subtype.ext (Prod.ext h h')
  have i13 : ∀ c c', f₁ c = f₁ c' → f₃ c = f₃ c' → c = c' := fun c c' h h' => by
    have h1 : c.1.1 = c'.1.1 := h
    have h2 : c.1.1 + c.1.2.snd • ε = c'.1.1 + c'.1.2.snd • ε := h'
    have h3 : π c.1.1 = c.1.2.fst := c.2
    have h4 : π c'.1.1 = c'.1.2.fst := c'.2
    rw [h1, add_right_inj] at h2
    exact i12 c c' h (TrivSqZeroExt.ext (by rw [h1, h4] at h3; exact h3.symm) (smul_left_injective E hε0 h2))
  have g12 : ∀ (s : B) (t : DualNumber E), π s = t.fst → ∃ c, f₁ c = s ∧ f₂ c = t := fun s t h => ⟨⟨(s, t), h⟩, rfl, rfl⟩
  have g13 : ∀ s t : B, q s = q t → ∃ c, f₁ c = s ∧ f₃ c = t := fun s t h => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h.symm)
    refine ⟨⟨(s, (π s, π c)), rfl⟩, rfl, ?_⟩
    change s + π c • ε = t
    rw [← hε, hc, add_sub_cancel]
  have s2 : Function.Surjective f₂ := fun t => (g12 (algebraMap E B t.fst) t (π.commutes _)).imp fun _ h => h.2
  have s3 : Function.Surjective f₃ := fun t => (g13 t t rfl).imp fun _ h => h.2
  have k2 : (fstHom E E E : DualNumber E →+* E).comp (f₂ : fib π →+* DualNumber E) =
      (π : B →+* E).comp (f₁ : fib π →+* B) := RingHom.ext fun c => Eq.symm c.2
  have k3 : (π : B →+* E).comp (f₃ : fib π →+* B) = (π : B →+* E).comp (f₁ : fib π →+* B) := RingHom.ext fun c => by
    change π (c.1.1 + c.1.2.snd • ε) = π c.1.1
    rw [map_add, map_smul, h0, smul_zero, add_zero]
  obtain ⟨R, hR1, hR3⟩ := glue_hom (f₁ : fib π →+* B) (f₃ : fib π →+* B) (q : B →+* B ⧸ I) (q : B →+* B ⧸ I) i13 g13
    (conjBy n₁ u₁) r ((map_conjBy _ _ _).trans e'.symm)
  have hR := dcr_pair f₁ f₃ i13 (hR1 ▸ hr₁) (hR3 ▸ hr)
  obtain ⟨u₂, n₂, hu₂, hn₂, hn₂', e₂⟩ := dual_ord hP D E _ (dcr_map f₂ s2 k2 hR)
  obtain ⟨u, hu1, hu2⟩ := glue_hom (f₁ : fib π →+* B) (f₂ : fib π →+* DualNumber E) (π : B →+* E)
    (fstHom E E E : DualNumber E →+* E) i12 g12 u₁ u₂ (hu₁.red.trans hu₂.red.symm)
  obtain ⟨n, hn1, hn2⟩ := glue_GL (f₁ : fib π →+* B) (f₂ : fib π →+* DualNumber E) (π : B →+* E)
    (fstHom E E E : DualNumber E →+* E) i12 g12 n₁ n₂ (hc₁.trans ((congOne_iff _ _).1 hn₂).symm)
  subst hu1 hu2 hn1 hn2
  rw [← hR3]
  refine dord_map f₃ s3 k3 ⟨u, n, ⟨dcr_pair f₁ f₂ i12 hu₁.toInDcrAt hu₂.toInDcrAt, fun g a b h => ?_⟩,
    (congOne_iff _ _).2 hc₁, fun a b h => ?_, MonoidHom.ext fun g => ?_⟩
  · exact i12 _ _ ((hu₁.tri g a b h).trans (map_zero _).symm) ((hu₂.tri g a b h).trans (map_zero _).symm)
  · exact i12 _ _ (((map_sub_one _ n a b).symm.trans (hn₁ a b h)).trans (map_zero _).symm)
      (((map_sub_one _ n a b).symm.trans (hn₂' a b h)).trans (map_zero _).symm)
  · exact gg_ext (f₁ : fib π →+* B) (f₂ : fib π →+* DualNumber E) i12
      (DFunLike.congr_fun (hR1.trans (map_conjBy _ n u).symm) g) (DFunLike.congr_fun (e₂.trans (map_conjBy _ n u).symm) g)
end UpperTheory.V.Loc
