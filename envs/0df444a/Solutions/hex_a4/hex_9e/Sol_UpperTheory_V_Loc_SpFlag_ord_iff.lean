-- Prove2me | solution 1 for UpperTheory.V.Loc.SpFlag.ord_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:22:34.023973+00:00
-- url     : https://prove2.me/submissions/1c8bdaa7-a5ba-49b4-9314-8382a465c21c

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_2b.hex_d6.Thm_UpperTheory_V_Loc_SpFlag_tri_mul_diag
import Theorems.hex_b7.hex_be.Thm_UpperTheory_V_Loc_SpFlag_sandwich
import Theorems.hex_2c.hex_08.Thm_UpperTheory_V_Loc_SpFlag_exists_diag
import Theorems.hex_a5.hex_f6.Thm_UpperTheory_V_Loc_SpFlag_exists_symp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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



set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]
namespace UpperTheory.V.Loc.SpFlag
theorem _root_.solution {H : Type} [Group H] (π : R →+* E) (hπ : ∀ a, π a = 1 → IsUnit a) (I : Subgroup H) (ps : Fin 4 → H → R)
    {s₀ : H} (hs : s₀ ∈ I) (r : H →* M4 R) {ν : R}
    (hd : ∀ i j, i ≠ j → IsUnit (ps i s₀ - ps j s₀)) (hu : ∀ i, IsUnit (ps i s₀)) (hν : ∀ i, ps i.rev s₀ * ps i s₀ = ν)
    (hX : IsGSp ν (r s₀)) (hred : (r s₀).map π = Matrix.diagonal fun a => π (ps a s₀)) :
    Ord I ps s₀ r ↔ ∃ (h : (M4 R)ˣ) (κ : Fin 4 → H →* Rˣ), IsGSp 1 (h : M4 R) ∧ (h : M4 R).map π = 1 ∧ FlagIn r h κ ∧
      ∀ i, ∀ s ∈ I, (κ i s : R) = ps i s := by
  classical
  have conj_mul : ∀ (u : (M4 R)ˣ) (A B : M4 R),
      ((u⁻¹ : (M4 R)ˣ) : M4 R) * (A * B) * (u : M4 R) =
        (((u⁻¹ : (M4 R)ˣ) : M4 R) * A * (u : M4 R)) * (((u⁻¹ : (M4 R)ˣ) : M4 R) * B * (u : M4 R)) := by
    intro u A B
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have conj_sub : ∀ (u : (M4 R)ˣ) (A : M4 R) (a : R),
      ((u⁻¹ : (M4 R)ˣ) : M4 R) * (A - a • 1) * (u : M4 R) =
        ((u⁻¹ : (M4 R)ˣ) : M4 R) * A * (u : M4 R) - a • 1 := by
    intro u A a
    rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.inv_mul]
  constructor
  · intro hO
    obtain ⟨k, hk, hk1, -⟩ := exists_diag π hπ hd hO.charpoly hred
    obtain ⟨h, hh, hh1, hhS⟩ := exists_symp π hπ hd hu hν hX hk hk1
    have htri : ∀ g, (((h⁻¹ : (M4 R)ˣ) : M4 R) * r g * (h : M4 R)).BlockTriangular id :=
      fun g a b hab => (sandwich hd hh (r g) b a).mp (hO.stable g b a hab)
    have hdm : ∀ g g' i, (((h⁻¹ : (M4 R)ˣ) : M4 R) * r (g * g') * (h : M4 R)) i i =
        (((h⁻¹ : (M4 R)ˣ) : M4 R) * r g * (h : M4 R)) i i *
          (((h⁻¹ : (M4 R)ˣ) : M4 R) * r g' * (h : M4 R)) i i := by
      intro g g' i
      rw [map_mul, conj_mul]
      exact tri_mul_diag (htri g) (htri g') i
    have hd1 : ∀ i, (((h⁻¹ : (M4 R)ˣ) : M4 R) * r 1 * (h : M4 R)) i i = 1 := by
      intro i
      rw [map_one, mul_one, Units.inv_mul, Matrix.one_apply_eq]
    let κ : Fin 4 → H →* Rˣ := fun i =>
      { toFun := fun g => ⟨(((h⁻¹ : (M4 R)ˣ) : M4 R) * r g * (h : M4 R)) i i,
          (((h⁻¹ : (M4 R)ˣ) : M4 R) * r g⁻¹ * (h : M4 R)) i i,
          by rw [← hdm, mul_inv_cancel, hd1], by rw [← hdm, inv_mul_cancel, hd1]⟩
        map_one' := Units.ext (hd1 i)
        map_mul' := fun g g' => Units.ext (hdm g g' i) }
    refine ⟨h, κ, hhS, hh1, fun g => ⟨fun a b hab => htri g hab, fun i => rfl⟩, fun i s hs' => ?_⟩
    have e := (sandwich hd hh (r s - ps i s • 1) i i).mp (hO.inert s hs' i)
    rw [conj_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_eq_zero] at e
    exact e
  · rintro ⟨h, κ, -, hh1, hF, hκ⟩
    have hG : ∀ g, (((h⁻¹ : (M4 R)ˣ) : M4 R) * r g * (h : M4 R)).BlockTriangular id :=
      fun g a b hab => (hF g).1 a b hab
    have hTd : ∀ i, (((h⁻¹ : (M4 R)ˣ) : M4 R) * r s₀ * (h : M4 R)) i i = ps i s₀ := fun i => by
      rw [(hF s₀).2 i, hκ i s₀ hs]
    have hcT : (((h⁻¹ : (M4 R)ˣ) : M4 R) * r s₀ * (h : M4 R)).charpoly =
        ∏ j, (Polynomial.X - C (ps j s₀)) := by
      rw [Matrix.charpoly_of_isUpperTriangular _ (hG s₀)]
      simp only [hTd]
    have hc : (r s₀).charpoly = ∏ j, (Polynomial.X - C (ps j s₀)) := by
      rw [← hcT, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
    have hinv1 : ((h⁻¹ : (M4 R)ˣ) : M4 R).map π = 1 := by
      have e : π.mapMatrix (((h⁻¹ : (M4 R)ˣ) : M4 R) * (h : M4 R)) = 1 := by
        rw [Units.inv_mul, map_one]
      rw [map_mul] at e
      change ((h⁻¹ : (M4 R)ˣ) : M4 R).map π * (h : M4 R).map π = 1 at e
      rw [hh1, mul_one] at e
      exact e
    have hTred : (((h⁻¹ : (M4 R)ˣ) : M4 R) * r s₀ * (h : M4 R)).map π =
        Matrix.diagonal fun a => π (ps a s₀) := by
      change π.mapMatrix _ = _
      rw [map_mul, map_mul]
      change ((h⁻¹ : (M4 R)ˣ) : M4 R).map π * (r s₀).map π * (h : M4 R).map π = _
      rw [hinv1, hh1, hred, one_mul, mul_one]
    obtain ⟨k, hk, -, hktri⟩ := exists_diag π hπ hd hcT hTred
    have hkt := hktri (hG s₀)
    have hkinv : ((k⁻¹ : (M4 R)ˣ) : M4 R).BlockTriangular id := by
      rw [Matrix.coe_units_inv]
      letI := k.invertible
      exact Matrix.blockTriangular_inv_of_blockTriangular hkt
    have hh' : r s₀ * ((h * k : (M4 R)ˣ) : M4 R) =
        ((h * k : (M4 R)ˣ) : M4 R) * Matrix.diagonal fun a => ps a s₀ := by
      rw [Units.val_mul]
      calc r s₀ * ((h : M4 R) * (k : M4 R))
          = (h : M4 R) * ((((h⁻¹ : (M4 R)ˣ) : M4 R) * r s₀ * (h : M4 R)) * (k : M4 R)) := by
            simp only [mul_assoc, Units.mul_inv_cancel_left]
        _ = (h : M4 R) * ((k : M4 R) * Matrix.diagonal fun a => ps a s₀) := by rw [hk]
        _ = _ := by rw [mul_assoc]
    have hconj : ∀ M : M4 R, (((h * k)⁻¹ : (M4 R)ˣ) : M4 R) * M * ((h * k : (M4 R)ˣ) : M4 R) =
        ((k⁻¹ : (M4 R)ˣ) : M4 R) * (((h⁻¹ : (M4 R)ˣ) : M4 R) * M * (h : M4 R)) * (k : M4 R) := by
      intro M
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    refine ⟨hc, fun g i j hij => ?_, fun s hs' i => ?_⟩
    · rw [sandwich hd hh' (r g) i j, hconj]
      exact ((hkinv.mul (hG g)).mul hkt) hij
    · rw [sandwich hd hh' _ i i, hconj, conj_sub h, conj_sub k, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_eq_zero, tri_mul_diag (hkinv.mul (hG s)) hkt,
        tri_mul_diag hkinv (hG s), (hF s).2 i, hκ i s hs']
      have e1 : ((k⁻¹ : (M4 R)ˣ) : M4 R) i i * (k : M4 R) i i = 1 := by
        rw [← tri_mul_diag hkinv hkt, Units.inv_mul, Matrix.one_apply_eq]
      linear_combination (ps i s) * e1
end UpperTheory.V.Loc.SpFlag
