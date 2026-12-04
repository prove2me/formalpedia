-- Prove2me | solution 1 for UpperTheory.V.Z.J.cjFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:49.254355+00:00
-- url     : https://prove2.me/submissions/aec1b11f-b409-42b4-a07f-8ac538fa446d

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Definitions.hex_4b.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CjFacts
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_f7.hex_9e.Thm_UpperTheory_V_Z_J_okFin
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
namespace UpperTheory.V.Z.J.ConjugationUpperEntries
section Abs
variable {C : Type} [CommRing C]
private theorem up_entries {T : Matrix (Fin 3) (Fin 3) C} (h : UpT T) : T 1 0 = 0 ∧ T 2 0 = 0 ∧ T 2 1 = 0 :=
  ⟨h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)⟩
private theorem up_of {T : Matrix (Fin 3) (Fin 3) C} (h1 : T 1 0 = 0) (h2 : T 2 0 = 0) (h3 : T 2 1 = 0) : UpT T := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3 | exact absurd hij (by decide)
private theorem inv_entries {T B : Matrix (Fin 3) (Fin 3) C} (hT : UpT T) (hB : UpT B) (h : T * B = 1) :
    T 0 0 * B 0 0 = 1 ∧ T 1 1 * B 1 1 = 1 ∧ T 2 2 * B 2 2 = 1 ∧ T 0 0 * B 0 1 + T 0 1 * B 1 1 = 0 ∧
      T 1 1 * B 1 2 + T 1 2 * B 2 2 = 0 := by
  obtain ⟨a1, a2, a3⟩ := up_entries hT
  obtain ⟨b1, b2, b3⟩ := up_entries hB
  have e : ∀ i j, (T * B) i j = (1 : Matrix (Fin 3) (Fin 3) C) i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e01 := e 0 1
  have e12 := e 1 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, a1, a2, a3, b1, b2, b3,
    mul_zero, zero_mul, add_zero, zero_add] at e00 e11 e22 e01 e12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using e00
  · simpa using e11
  · simpa using e22
  · simpa using e01
  · simpa using e12
private theorem conj_apply (T X B : Matrix (Fin 3) (Fin 3) C) (i j : Fin 3) :
    (T * X * B) i j = (T i 0 * X 0 0 + T i 1 * X 1 0 + T i 2 * X 2 0) * B 0 j +
      (T i 0 * X 0 1 + T i 1 * X 1 1 + T i 2 * X 2 1) * B 1 j +
      (T i 0 * X 0 2 + T i 1 * X 1 2 + T i 2 * X 2 2) * B 2 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
private theorem conj_facts {T B X : Matrix (Fin 3) (Fin 3) C} (hT : UpT T) (hB : UpT B) (h : T * B = 1) (hX : UpT X) :
    UpT (T * X * B) ∧ (∀ i, (T * X * B) i i = X i i) ∧ ∀ i : Fin 2, (T * X * B) i.castSucc i.succ =
      T i.castSucc i.castSucc * B i.succ i.succ * X i.castSucc i.succ -
        T i.castSucc i.succ * B i.succ i.succ * (X i.castSucc i.castSucc - X i.succ i.succ) := by
  obtain ⟨a1, a2, a3⟩ := up_entries hT
  obtain ⟨b1, b2, b3⟩ := up_entries hB
  obtain ⟨x1, x2, x3⟩ := up_entries hX
  obtain ⟨i00, i11, i22, i01, i12⟩ := inv_entries hT hB h
  have d0 : (T * X * B) 0 0 = X 0 0 := by
    rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination X 0 0 * i00
  have d1 : (T * X * B) 1 1 = X 1 1 := by
    rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination X 1 1 * i11
  have d2 : (T * X * B) 2 2 = X 2 2 := by
    rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination X 2 2 * i22
  have s0 : (T * X * B) 0 1 = T 0 0 * B 1 1 * X 0 1 - T 0 1 * B 1 1 * (X 0 0 - X 1 1) := by
    rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination X 0 0 * i01
  have s1 : (T * X * B) 1 2 = T 1 1 * B 2 2 * X 1 2 - T 1 2 * B 2 2 * (X 1 1 - X 2 2) := by
    rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination X 1 1 * i12
  refine ⟨up_of ?_ ?_ ?_, ?_, ?_⟩
  · rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
  · rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
  · rw [conj_apply]
    simp only [a1, a2, a3, b1, b2, b3, x1, x2, x3, mul_zero, zero_mul, add_zero, zero_add]
  · intro i
    fin_cases i
    exacts [d0, d1, d2]
  · intro i
    fin_cases i
    exacts [s0, s1]
private theorem conj_single {T B : Matrix (Fin 3) (Fin 3) C} (hT : UpT T) (hB : UpT B) (x : C) :
    T * Matrix.single 0 2 x * B = Matrix.single 0 2 (T 0 0 * B 2 2 * x) := by
  obtain ⟨a1, a2, a3⟩ := up_entries hT
  obtain ⟨b1, b2, b3⟩ := up_entries hB
  ext i j
  rw [conj_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, a1, a2, a3, b1, b2, b3] <;> ring
private theorem up_of_conj {T B Y : Matrix (Fin 3) (Fin 3) C} (hT : UpT T) (hBT : B * T = 1)
    (hY : UpT (T * Y * B - Y)) (u0 : IsUnit (T 2 2 - T 0 0)) (u1 : IsUnit (T 1 1 - T 0 0))
    (u2 : IsUnit (T 2 2 - T 1 1)) : UpT Y := by
  obtain ⟨a1, a2, a3⟩ := up_entries hT
  have hBT' := hBT
  generalize hZ : T * Y * B - Y = Z at hY
  obtain ⟨z1, z2, z3⟩ := up_entries hY
  have key : T * Y - Y * T = Z * T := by
    rw [← hZ, Matrix.sub_mul, Matrix.mul_assoc (T * Y), hBT', Matrix.mul_one]
  have e20 := congrFun (congrFun key 2) 0
  have e10 := congrFun (congrFun key 1) 0
  have e21 := congrFun (congrFun key 2) 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, z1, z2, z3,
    mul_zero, zero_mul, add_zero, zero_add] at e20 e10 e21
  have y20 : Y 2 0 = 0 := by
    have : (T 2 2 - T 0 0) * Y 2 0 = 0 := by linear_combination e20
    exact u0.mul_right_eq_zero.mp this
  have y10 : Y 1 0 = 0 := by
    have : (T 1 1 - T 0 0) * Y 1 0 = 0 := by linear_combination e10 - T 1 2 * y20
    exact u1.mul_right_eq_zero.mp this
  have y21 : Y 2 1 = 0 := by
    have : (T 2 2 - T 1 1) * Y 2 1 = 0 := by linear_combination e21 + T 0 1 * y20
    exact u2.mul_right_eq_zero.mp this
  exact up_of y10 y20 y21
variable {O : Type} [CommRing O]
private theorem map_pair (φ : O →+* C) {A B : Matrix (Fin 3) (Fin 3) O} (h : A * B = 1) :
    A.map φ * B.map φ = 1 := by
  rw [← Matrix.map_mul, h]
  simp
private theorem up_map (φ : O →+* C) {A : Matrix (Fin 3) (Fin 3) O} (h : UpT A) : UpT (A.map φ) :=
  fun i j hij => by rw [Matrix.map_apply, h i j hij, map_zero]
private theorem smul_q (I : Ideal O) (a : O) (x : O ⧸ I) : a • x = Ideal.Quotient.mk I a * x := by
  rw [Algebra.smul_def]; rfl
end Abs
end UpperTheory.V.Z.J.ConjugationUpperEntries
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
open UpperTheory.V.Z.J.ConjugationUpperEntries
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (t : D →* GL (Fin 3) O) (k : ℕ), (l : O) ≠ 0 → TriRep t → (∃ ρ : Representation ℤ D (Matrix (Fin 3) (Fin 3) (Ok l O k)), (∀ s X, ρ s X = cj k t s X) ∧ IsOpen (ρ.ker : Set D)) ∧ (∀ s, UpT (((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O) ∧ ∀ i, (t s : Matrix (Fin 3) (Fin 3) O) i i * ((t s)⁻¹ : GL (Fin 3) O) i i = 1) ∧ (∀ s (X : Matrix (Fin 3) (Fin 3) (Ok l O k)), UpT X → UpT (cj k t s X) ∧ (∀ i, cj k t s X i i = X i i) ∧ ∀ i : Fin 2, cj k t s X i.castSucc i.succ = ((t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.castSucc * ((t s)⁻¹ : GL (Fin 3) O) i.succ i.succ) • X i.castSucc i.succ - ((t s : Matrix (Fin 3) (Fin 3) O) i.castSucc i.succ * ((t s)⁻¹ : GL (Fin 3) O) i.succ i.succ) • (X i.castSucc i.castSucc - X i.succ i.succ)) ∧ (∀ s (x : Ok l O k), cj k t s (Matrix.single 0 2 x) = Matrix.single 0 2 (((t s : Matrix (Fin 3) (Fin 3) O) 0 0 * ((t s)⁻¹ : GL (Fin 3) O) 2 2) • x)) ∧ ∀ Y : Matrix (Fin 3) (Fin 3) (Ok l O k), (∀ s, UpT (cj k t s Y - Y)) → UpT Y := by
  intro l _ O _ _ _ _ _ D _ _ _ _ t k hl ht
  let mk := Ideal.Quotient.mk (Ideal.span {(l : O) ^ k})
  have hT : ∀ s, UpT (t s : Matrix (Fin 3) (Fin 3) O) := ht.tri
  have hTB : ∀ s, (t s : Matrix (Fin 3) (Fin 3) O) * ((t s)⁻¹ : GL (Fin 3) O) = 1 :=
    fun s => (t s).mul_inv
  have hBT : ∀ s, (((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O) * (t s : Matrix (Fin 3) (Fin 3) O) = 1 :=
    fun s => (t s).inv_mul
  have hB : ∀ s, UpT (((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O) := by
    intro s
    letI := (t s).invertible
    have h1 : Matrix.BlockTriangular (t s : Matrix (Fin 3) (Fin 3) O) id :=
      fun i j hij => hT s i j hij
    have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
    intro i j hij
    rw [Matrix.coe_units_inv]
    exact h2 hij
  have hdiag : ∀ s i, (t s : Matrix (Fin 3) (Fin 3) O) i i * ((t s)⁻¹ : GL (Fin 3) O) i i = 1 := by
    intro s
    obtain ⟨i0, i1, i2, -, -⟩ := inv_entries (hT s) (hB s) (hTB s)
    intro i
    fin_cases i
    exacts [i0, i1, i2]
  refine ⟨?_, fun s => ⟨hB s, hdiag s⟩, ?_, ?_, ?_⟩
  · let F : D → (Matrix (Fin 3) (Fin 3) (Ok l O k) →ₗ[ℤ] Matrix (Fin 3) (Fin 3) (Ok l O k)) := fun s =>
      LinearMap.mulRight ℤ ((((t s)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O).map mk) ∘ₗ
        LinearMap.mulLeft ℤ ((t s : Matrix (Fin 3) (Fin 3) O).map mk)
    let ρ : Representation ℤ D (Matrix (Fin 3) (Fin 3) (Ok l O k)) :=
      { toFun := F
        map_one' := by
          refine LinearMap.ext fun X => ?_
          simp [F]
        map_mul' := by
          intro a b
          refine LinearMap.ext fun X => ?_
          simp [F, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_inv_rev] }
    refine ⟨ρ, fun s X => rfl, ?_⟩
    obtain ⟨N, hN⟩ := (okFin l O hl).2.2.2.2.1 k
    let U : Set D := ⋂ i, ⋂ j, {g | Ideal.Quotient.mk (maximalIdeal O ^ N) ((t g : Matrix (Fin 3) (Fin 3) O) i j) =
      Ideal.Quotient.mk (maximalIdeal O ^ N) ((t 1 : Matrix (Fin 3) (Fin 3) O) i j)}
    have hU : IsOpen U :=
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (ht.cont i j N).isOpen_fiber _
    have h1U : (1 : D) ∈ U := by simp [U]
    have hUK : U ⊆ (ρ.ker : Set D) := by
      intro g hg
      simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hg
      have hT1 : (t g : Matrix (Fin 3) (Fin 3) O).map mk = (t 1 : Matrix (Fin 3) (Fin 3) O).map mk := by
        ext i j
        exact Ideal.Quotient.eq.mpr (hN (Ideal.Quotient.eq.mp (hg i j)))
      have hone : (t 1 : Matrix (Fin 3) (Fin 3) O).map mk = 1 := by simp
      have hB1 : (((t g)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O).map mk = 1 := by
        have h := map_pair mk (hTB g)
        rw [hT1, hone, Matrix.one_mul] at h
        exact h
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      refine LinearMap.ext fun X => ?_
      change (t g : Matrix (Fin 3) (Fin 3) O).map mk * X * (((t g)⁻¹ : GL (Fin 3) O) : Matrix (Fin 3) (Fin 3) O).map mk = X
      rw [hT1, hone, hB1, Matrix.one_mul, Matrix.mul_one]
    exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds h1U) hUK)
  · intro s X hX
    obtain ⟨u, d, sd⟩ := conj_facts (up_map mk (hT s)) (up_map mk (hB s)) (map_pair mk (hTB s)) hX
    refine ⟨u, d, fun i => ?_⟩
    rw [smul_q, smul_q, map_mul, map_mul]
    exact sd i
  · intro s x
    rw [smul_q, map_mul]
    exact conj_single (up_map mk (hT s)) (up_map mk (hB s)) x
  · intro Y hY
    obtain ⟨s, hd⟩ := ht.dist
    refine up_of_conj (up_map mk (hT s)) (map_pair mk (hBT s)) (hY s) ?_ ?_ ?_
    · rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
      exact (hd 2 0 (by decide)).map _
    · rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
      exact (hd 1 0 (by decide)).map _
    · rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
      exact (hd 2 1 (by decide)).map _
end UpperTheory.V.Z.J
