-- Prove2me | solution 1 for UpperTheory.V.Z.J.derOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:49.623499+00:00
-- url     : https://prove2.me/submissions/e601ec79-db77-4bf6-b421-d2a2f471c1e1

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrOfbox
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_64.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_LiftOfBar
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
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
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_40.hex_fc.Thm_UpperTheory_V_Alg_co_sqz
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_59.hex_0b.Thm_UpperTheory_V_Fr_Box_map_map
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_14.hex_62.Thm_UpperTheory_V_Fr_pr_ofbox
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
private theorem sq_exp {C Q : Type} [CommRing C] [CommRing Q] (n : ℕ) (π : C →+* Q) (μ : Q →+ C)
    (hm : ∀ a c, μ (π a * c) = a * μ c) (h0 : ∀ c, π (μ c) = 0) :
    ∃ e : Matrix (Fin n) (Fin n) Q → GL (Fin n) C, (∀ X, (e X : Matrix (Fin n) (Fin n) C) = 1 + X.map μ) ∧
      (∀ X Y, e (X + Y) = e X * e Y) ∧ (∀ X, (e X)⁻¹ = e (-X)) ∧
      ∀ (x : GG n C) (X : Matrix (Fin n) (Fin n) Q), x * GG.ofGL (e X) = GG.ofGL (e ((GG.map π x).adFun X)) * x := by
  have hL : ∀ (A : Matrix (Fin n) (Fin n) C) (X : Matrix (Fin n) (Fin n) Q),
      A * X.map μ = (A.map π * X).map μ := fun A X => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, hm]
  have hR : ∀ (A : Matrix (Fin n) (Fin n) C) (X : Matrix (Fin n) (Fin n) Q),
      X.map μ * A = (X * A.map π).map μ := fun A X => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (X i k), hm, mul_comm]
  have h1 : ∀ X Y : Matrix (Fin n) (Fin n) Q, X.map μ * Y.map μ = 0 := fun X Y => by
    rw [hL]
    have : (X.map μ).map π = 0 := by
      ext i j
      exact h0 _
    rw [this, Matrix.zero_mul]
    ext i j
    simp
  have hadd : ∀ X Y : Matrix (Fin n) (Fin n) Q,
      (1 + X.map μ) * (1 + Y.map μ) = 1 + (X + Y).map μ := fun X Y => by
    have : (X + Y).map μ = X.map μ + Y.map μ := by
      ext i j
      simp
    rw [this, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have hz : (0 : Matrix (Fin n) (Fin n) Q).map μ = 0 := by
    ext i j
    simp
  let e : Matrix (Fin n) (Fin n) Q → GL (Fin n) C := fun X =>
    ⟨1 + X.map μ, 1 + (-X).map μ, by rw [hadd, add_neg_cancel, hz, add_zero],
      by rw [hadd, neg_add_cancel, hz, add_zero]⟩
  have he : ∀ X, (e X : Matrix (Fin n) (Fin n) C) = 1 + X.map μ := fun X => rfl
  have hinv : ∀ X, (e X)⁻¹ = e (-X) := fun X => Units.ext rfl
  have hconj : ∀ (a : GL (Fin n) C) (X : Matrix (Fin n) (Fin n) Q),
      a * e X = e ((a : Matrix (Fin n) (Fin n) C).map π * X *
        (((GeneralLinearGroup.map π a)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) Q)) * a := fun a X => by
    apply Units.ext
    have h1 : (((GeneralLinearGroup.map π a)⁻¹ : GL (Fin n) _) :
          Matrix (Fin n) (Fin n) Q) * (a : Matrix (Fin n) (Fin n) C).map π = 1 :=
      (GeneralLinearGroup.map π a).inv_mul
    rw [Units.val_mul, Units.val_mul, he, he, Matrix.mul_add, Matrix.add_mul, hL, hR, Matrix.mul_assoc,
      h1, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hth : ∀ X, theta (e X) = e (thetaLie X) := fun X => by
    apply Units.ext
    have hJ : (Jmat C n).map π = Jmat Q n := Jmat_map π n
    rw [theta_val, hinv, he, he, Matrix.transpose_add, Matrix.transpose_one, ← Matrix.transpose_map,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Jmat_mul_Jmat, hL, hR, hJ, thetaLie,
      Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨e, he, fun X Y => Units.ext (hadd X Y).symm, hinv, ?_⟩
  rintro ⟨a, s⟩ X
  have hm : ((-1 : ℤˣ) = 1) = False := by decide
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      sgnAct_one, GG.adFun, GG.map_right]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [sgnAct_one, if_true]
      exact hconj a X
    · simp only [sgnAct_neg_one, hm, if_false, hth]
      exact hconj a _
  · simp
private theorem upT_mul {C : Type} [CommRing C] {n : ℕ} {A B : Matrix (Fin n) (Fin n) C} (hA : UpT A) (hB : UpT B) :
    UpT (A * B) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases lt_or_ge b i with h' | h'
    · rw [hA i b h', zero_mul]
    · rw [hB b j (lt_of_lt_of_le h h'), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h' | h'
      · rw [hA i b h', zero_mul]
      · rw [hB b i h', mul_zero]
    · simp
private theorem box_def {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] {F : Frame l κ} {n : ℕ}
    {C Q : Type} [CommRing C] [CommRing Q] (π : C →+* Q) (μ : Q →+ C)
    (hm : ∀ a c, μ (π a * c) = a * μ c) (h0 : ∀ c, π (μ c) = 0) (B : Box F n C)
    (z : F.Γ → Matrix (Fin n) (Fin n) Q) (hz : ∀ s t, z (s * t) = z s + (B.map π).ad s (z t))
    (z' : ∀ v, F.Gv v → Matrix (Fin n) (Fin n) Q) (Y : F.V → Matrix (Fin n) (Fin n) Q)
    (hz' : ∀ v s, UpT (z' v s))
    (hY : ∀ v s, z (F.loc v s) = ((((B.map π).g v)⁻¹ : GL (Fin n) Q) : Matrix (Fin n) (Fin n) Q) * z' v s *
      ((B.map π).g v : Matrix (Fin n) (Fin n) Q) + ((B.map π).ad (F.loc v s) (Y v) - Y v)) :
    ∃ B' : Box F n C, (∀ s, (B'.r s).mat = (1 + (z s).map μ) * (B.r s).mat) ∧
      ∀ v s i, ((B'.g v : Matrix (Fin n) (Fin n) C) * (B'.r (F.loc v s)).mat *
        (((B'.g v)⁻¹ : GL (Fin n) C) : Matrix (Fin n) (Fin n) C)) i i =
        (1 + μ (z' v s i i)) * ((B.g v : Matrix (Fin n) (Fin n) C) * (B.r (F.loc v s)).mat *
        (((B.g v)⁻¹ : GL (Fin n) C) : Matrix (Fin n) (Fin n) C)) i i := by
  obtain ⟨e, e1, e2, e3, e4⟩ := sq_exp n π μ hm h0
  have e5 : ∀ s X, B.r s * GG.ofGL (e X) = GG.ofGL (e ((B.map π).ad s X)) * B.r s := fun s X => e4 _ X
  have z1 : z 1 = 0 := by
    have := hz 1 1
    rw [mul_one, map_one, Module.End.one_apply] at this
    exact left_eq_add.1 this
  have e0 : e 0 = 1 := by
    have := e2 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  let r : F.Γ →* GG n C :=
    { toFun := fun s => GG.ofGL (e (z s)) * B.r s
      map_one' := by rw [z1, e0, map_one, map_one, mul_one]
      map_mul' := fun s t => by
        rw [hz, e2, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (B.r s), e5, mul_assoc] }
  have hl : ∀ s, (r s).left = e (z s) * (B.r s).left := fun s => by
    show (GG.ofGL (e (z s)) * B.r s).left = _
    simp
  have hloc : ∀ v s, (B.r (F.loc v s)).right = 1 := fun v s => (B.nu _).trans (F.loc0 v s).2
  have key : ∀ v s, (B.g v * e (Y v)) * (r (F.loc v s)).left * (B.g v * e (Y v))⁻¹ =
      e (z' v s) * (B.g v * (B.r (F.loc v s)).left * (B.g v)⁻¹) := fun v s => by
    have a1 : (B.r (F.loc v s)).left * e (-Y v) = e (-(B.map π).ad (F.loc v s) (Y v)) * (B.r (F.loc v s)).left := by
      have := congrArg SemidirectProduct.left (e5 (F.loc v s) (-Y v))
      simpa [hloc] using this
    have a2 : ∀ X, B.g v * e X = e (((B.map π).g v : Matrix (Fin n) (Fin n) Q) * X *
        ((((B.map π).g v)⁻¹ : GL (Fin n) Q) : Matrix (Fin n) (Fin n) Q)) * B.g v := fun X => by
      have := congrArg SemidirectProduct.left (e4 (GG.ofGL (B.g v)) X)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        sgnAct_one, GG.adFun, GG.map_right, if_true] at this
      exact this
    have a3 : Y v + (z (F.loc v s) + -(B.map π).ad (F.loc v s) (Y v)) =
        ((((B.map π).g v)⁻¹ : GL (Fin n) Q) : Matrix (Fin n) (Fin n) Q) * z' v s *
          ((B.map π).g v : Matrix (Fin n) (Fin n) Q) := by
      rw [hY]
      abel
    calc _ = B.g v * (e (Y v) * (e (z (F.loc v s)) * ((B.r (F.loc v s)).left * e (-Y v)))) * (B.g v)⁻¹ := by
          rw [hl, _root_.mul_inv_rev, e3]
          simp only [mul_assoc]
      _ = B.g v * e (Y v + (z (F.loc v s) + -(B.map π).ad (F.loc v s) (Y v))) *
          (B.r (F.loc v s)).left * (B.g v)⁻¹ := by
          rw [a1, e2, e2]
          simp only [mul_assoc]
      _ = _ := by
          rw [a3, a2]
          simp only [mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.mul_inv_cancel_left]
  have key' : ∀ v s, ((B.g v * e (Y v) : GL (Fin n) C) : Matrix (Fin n) (Fin n) C) * (r (F.loc v s)).mat *
      (((B.g v * e (Y v))⁻¹ : GL (Fin n) C) : Matrix (Fin n) (Fin n) C) = (1 + (z' v s).map μ) *
      ((B.g v : Matrix (Fin n) (Fin n) C) * (B.r (F.loc v s)).mat *
        (((B.g v)⁻¹ : GL (Fin n) C) : Matrix (Fin n) (Fin n) C)) := fun v s => by
    rw [← e1]
    exact congrArg Units.val (key v s)
  have hu : ∀ v s, UpT (1 + (z' v s).map μ) := fun v s i j h => by
    rw [Matrix.add_apply, Matrix.map_apply, hz' v s i j h, map_zero, add_zero, Matrix.one_apply_ne h.ne']
  refine ⟨⟨r, fun s => ?_, fun v => B.g v * e (Y v), fun v s => ?_⟩, fun s => ?_, fun v s i => ?_⟩
  · show (GG.ofGL (e (z s)) * B.r s).right = _
    simp [B.nu]
  · rw [key']
    exact (upT_mul (hu v s) (B.tri v s)).1
  · rw [← e1]
    exact congrArg Units.val (hl s)
  · dsimp only
    rw [key', (upT_mul (hu v s) (B.tri v s)).2]
    simp
private theorem ac_map {O R R' Γ : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
    [CommRing R'] [Algebra O R'] [IsCO O R'] [TopologicalSpace Γ] (f : R →ₐ[O] R') {u : Γ → R}
    (h : AdicCont (maximalIdeal R) u) : AdicCont (maximalIdeal R') fun g => f (u g) := fun N => by
  have hle : maximalIdeal R ^ N ≤ (maximalIdeal R' ^ N).comap (f : R →+* R') := by
    refine le_trans (Ideal.pow_right_mono (fun y hy => ?_) N) (Ideal.le_comap_pow _ N)
    show f y ∈ maximalIdeal R'
    rw [← res_eq_zero_iff O, res_map, res_eq_zero_iff]
    exact hy
  exact (h N).comp (Ideal.quotientMap _ (f : R →+* R') hle)
private theorem ac_lc {X C : Type} [TopologicalSpace X] [CommRing C] {n : ℕ} (I : Ideal C)
    (a m : X → Matrix (Fin n) (Fin n) C) (ha : IsLocallyConstant a) (hm : ∀ i j, AdicCont I fun s => m s i j)
    (i j : Fin n) : AdicCont I fun s => (a s * m s) i j := by
  intro N
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in nhds x, ∀ p q, Ideal.Quotient.mk (I ^ N) (m y p q) = Ideal.Quotient.mk (I ^ N) (m x p q) :=
    Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q =>
      (IsLocallyConstant.iff_eventually_eq _).1 (hm p q N) x
  refine (h.and ((IsLocallyConstant.iff_eventually_eq _).1 ha x)).mono fun y hy => ?_
  simp only [Matrix.mul_apply, map_sum, map_mul, hy.1, hy.2]
private theorem lift_of_bar {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)}
    {n : ℕ} {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R']
    (f : R →ₐ[O] R') (ρ : NRep F n R) :
    (ρ.map (f : R →+* R')).map (res O R' : R' →+* ResidueField O) = ρ.map (res O R : R →+* ResidueField O) := by
  rw [NRep.map_map]
  congr 1
  exact RingHom.ext fun x => res_map f x
private theorem sq_mul {O Q : Type} [CommRing O] [CommRing Q] [Algebra O Q] [Module Oᵐᵒᵖ Q] [IsCentralScalar O Q] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) Q) (A : Matrix (Fin n) (Fin n) O) (i j : Fin n) :
    (((1 + X.map (TrivSqZeroExt.inr : Q → TrivSqZeroExt O Q)) * A.map TrivSqZeroExt.inl :
      Matrix (Fin n) (Fin n) (TrivSqZeroExt O Q)) i j) =
      TrivSqZeroExt.inl (A i j) + TrivSqZeroExt.inr ((X * A.map (algebraMap O Q)) i j) := by
  rw [Matrix.add_mul, Matrix.one_mul]
  ext
  · simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Algebra.smul_def, mul_comm]
private theorem sq_facts {O Q : Type} [CommRing O] [CommRing Q] [Algebra O Q] [Module Oᵐᵒᵖ Q] [IsCentralScalar O Q] :
    (∀ (a : TrivSqZeroExt O Q) (c : Q), TrivSqZeroExt.inr (algebraMap O Q a.fst * c) = a * TrivSqZeroExt.inr c) ∧
    (∀ (a : O) (c : Q), (TrivSqZeroExt.inl a + TrivSqZeroExt.inr c : TrivSqZeroExt O Q).fst = a) ∧
    (∀ (a : O) (c : Q), (TrivSqZeroExt.inl a + TrivSqZeroExt.inr c : TrivSqZeroExt O Q).snd = c) ∧
    (∀ (a : O) (c : Q), ((1 + TrivSqZeroExt.inr c) * TrivSqZeroExt.inl a : TrivSqZeroExt O Q).fst = a) ∧
    (∀ a : O, ((1 + TrivSqZeroExt.inr (0 : Q)) * TrivSqZeroExt.inl a : TrivSqZeroExt O Q).snd = 0) :=
  ⟨fun a c => by ext <;> simp [Algebra.smul_def], by simp, by simp, by simp, by simp⟩
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (F : Frame l (ResidueField O)) (C₀ : ℕ), F.Ok C₀ → (l : O) ≠ 0 → ∀ (S : Space O F 3) (ξ : S.R →ₐ[O] O) (B : Box F 3 O), B.Of (S.ρ.map (ξ : S.R →+* O)) → B.Cont (maximalIdeal O) → ∀ k, 0 < k → ∀ z ∈ ZN B k, ∃ δ ∈ WDer S.ρ ξ (Ok l O k), ∀ (s : F.G0) i j, δ (S.ρ.r s i j) = (z s * ((boxK B k).r s).mat) i j := by
  intro l _ O _ _ _ _ _ F C₀ hF _ S ξ B hB hC k _ z hz
  obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4, z5⟩ := hz
  choose z' hz' Y hY using z3
  let Q := Ok l O k
  let C := TrivSqZeroExt O Q
  obtain ⟨q1, q2, q3, q4, q5⟩ := sq_facts (O := O) (Q := Q)
  haveI : IsCO O C := co_sqz O O Q fun _ => rfl
  let φ : C →ₐ[O] O := TrivSqZeroExt.fstHom O O Q
  let ι : O →ₐ[O] C := Algebra.ofId O C
  let π : C →+* Q := (Ideal.Quotient.mk _).comp (φ : C →+* O)
  let μ : Q →+ C := (TrivSqZeroExt.inrHom O Q).toAddMonoidHom
  have hm : ∀ a c, μ (π a * c) = a * μ c := q1
  obtain ⟨B', b1, b2⟩ := box_def π μ hm (fun c => map_zero (Ideal.Quotient.mk _)) (B.map (ι : O →+* C)) z z2 z' Y
    (fun v => (hz' v).2.2.1) hY
  have b3 : ∀ s i j, (B'.r s).mat i j = TrivSqZeroExt.inl ((B.r s).mat i j) +
      TrivSqZeroExt.inr ((z s * ((boxK B k).r s).mat) i j) := fun s i j => by
    rw [b1]
    exact sq_mul (z s) (B.r s).mat i j
  obtain ⟨ρ', h1, h2⟩ := pr_ofbox hF C (maximalIdeal C) B'
    (by
      refine Matrix.ext fun i j => ?_
      rw [b3, z4, hB.atc, Matrix.zero_mul, Matrix.zero_apply, TrivSqZeroExt.inr_zero, add_zero]
      by_cases h : i = j <;> simp [h, Matrix.one_apply])
    (fun i j h => by
      have a1 := z5 i j h
      have a2 := (S.ρ.map (ξ : S.R →+* O)).diag i j h
      rw [← hB.res, ← hB.res] at a2
      rw [Matrix.sub_apply, sub_eq_zero] at a1 a2 ⊢
      rw [b3, b3, a1, a2])
    (fun i j => by
      simp only [b1]
      exact ac_lc _ _ _ (z1.comp fun M => 1 + M.map μ) (fun p q => ac_map ι (hC p q)) i j)
  have b4 : ∀ v s i, (ρ'.ψ v i s : C) = (1 + TrivSqZeroExt.inr (z' v s i i)) *
      TrivSqZeroExt.inl (ξ (S.ρ.ψ v i s : S.R)) := fun v s i => by
    rw [← h1.psi, ← h1.res]
    refine (b2 v s i).trans ?_
    congr 1
    have := (hB.map (ι : O →+* C)).psi v i s
    rw [← (hB.map (ι : O →+* C)).res] at this
    exact this
  have h3 : ρ'.map (φ : C →+* O) = S.ρ.map (ξ : S.R →+* O) := by
    refine NRep.ext (MonoidHom.ext fun s => Matrix.ext fun i j => ?_)
      (funext fun v => funext fun i => MonoidHom.ext fun s => Units.ext ?_)
    · show (ρ'.r s i j).fst = _
      rw [← h1.res, b3, ← hB.res]
      exact q2 _ _
    · show (ρ'.ψ v i s : C).fst = ξ (S.ρ.ψ v i s : S.R)
      rw [b4]
      exact q4 _ _
  have h4 : ρ'.map (res O C : C →+* ResidueField O) = S.ρ.map (res O S.R : S.R →+* ResidueField O) := by
    rw [← lift_of_bar φ, h3, lift_of_bar]
  obtain ⟨f, hf, -⟩ := S.univ C ρ' ⟨h2, by rw [h4]; exact S.lift.2⟩
  obtain ⟨g, -, hg⟩ := S.univ O (S.ρ.map (ξ : S.R →+* O))
    ⟨⟨fun i j => ac_map ξ (S.lift.1.1 i j), fun v i => ac_map ξ (S.lift.1.2 v i)⟩, by
      rw [lift_of_bar]; exact S.lift.2⟩
  have h5 : φ.comp f = ξ := (hg _ (by rw [← h3, ← hf]; rfl)).trans (hg ξ rfl).symm
  have h6 : ∀ a, (f a).fst = ξ a := fun a => AlgHom.congr_fun h5 a
  refine ⟨(TrivSqZeroExt.sndHom O Q).comp f.toLinearMap, ⟨fun a b => ?_, fun v j s hs => ?_⟩, fun s i j => ?_⟩
  · show (f (a * b)).snd = ξ a • (f b).snd + ξ b • (f a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, h6, h6, op_smul_eq_smul]
  · show ((S.ρ.map (f : S.R →+* C)).ψ v j s : C).snd = 0
    rw [hf, b4, (hz' v).2.2.2 s hs]
    exact q5 _
  · show ((S.ρ.map (f : S.R →+* C)).r s i j).snd = _
    rw [hf, ← h1.res, b3]
    exact q3 _ _
end UpperTheory.V.Z.J
