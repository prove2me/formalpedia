-- Prove2me | solution 1 for UpperTheory.V.Loc.SpFlag.exists_symp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:40.819932+00:00
-- url     : https://prove2.me/submissions/3b864f7a-4d36-4dcb-88c1-15b754cd4480

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_b5.hex_78.Thm_UpperTheory_V_Loc_SpFlag_adj_mul
import Theorems.hex_b1.hex_ac.Thm_UpperTheory_V_Loc_SpFlag_adj_adj
import Theorems.hex_a5.hex_05.Thm_UpperTheory_V_Loc_SpFlag_adj_diagonal
import Theorems.hex_23.hex_ab.Thm_UpperTheory_V_Loc_SpFlag_adj_map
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
theorem _root_.solution (π : R →+* E) (hπ : ∀ a, π a = 1 → IsUnit a) {X : M4 R} {c : Fin 4 → R} {ν : R}
    (hd : ∀ i j, i ≠ j → IsUnit (c i - c j)) (hu : ∀ i, IsUnit (c i)) (hν : ∀ i, c i.rev * c i = ν) (hX : IsGSp ν X)
    {k : (M4 R)ˣ} (hk : X * k = k * Matrix.diagonal c) (hk1 : (k : M4 R).map π = 1) :
    ∃ h : (M4 R)ˣ, X * h = h * Matrix.diagonal c ∧ (h : M4 R).map π = 1 ∧ IsGSp 1 (h : M4 R) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : M4 R, N = adj (k : M4 R) * k := ⟨_, rfl⟩
  have hadj : adj (k : M4 R) * adj X = Matrix.diagonal (fun i : Fin 4 => c i.rev) * adj (k : M4 R) := by
    rw [← adj_mul, hk, adj_mul, adj_diagonal]
  have hGX : adj X * X = ν • 1 := hX
  have hrel : ν • N = Matrix.diagonal (fun i : Fin 4 => c i.rev) * N * Matrix.diagonal c := by
    have e : adj (k : M4 R) * adj X * (X * (k : M4 R)) =
        Matrix.diagonal (fun i : Fin 4 => c i.rev) * adj (k : M4 R) * ((k : M4 R) * Matrix.diagonal c) := by
      rw [hadj, hk]
    rw [hN]
    calc ν • (adj (k : M4 R) * k) = adj (k : M4 R) * (adj X * X) * k := by
          rw [hGX, mul_smul_comm, mul_one, smul_mul_assoc]
      _ = _ := by simpa only [mul_assoc] using e
  have hoff : ∀ a b, a ≠ b → N a b = 0 := by
    intro a b hab
    have e := congrFun (congrFun hrel a) b
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, ← hν a] at e
    have e2 : c a.rev * (N a b * (c a - c b)) = 0 := by linear_combination e
    exact (hd a b hab).mul_left_eq_zero.mp ((hu a.rev).mul_right_eq_zero.mp e2)
  have hsym : adj N = N := by rw [hN, adj_mul, adj_adj]
  have hs : ∀ b : Fin 4, sgn b * sgn b = 1 := by decide
  have hdiag : ∀ a, N a.rev a.rev = N a a := by
    intro a
    have e := congrFun (congrFun hsym a) a
    rw [adj_apply, hs a, one_smul] at e
    exact e
  have hNmap : N.map π = 1 := by
    change π.mapMatrix N = 1
    rw [hN, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, adj_map, hk1, mul_one,
      ← Matrix.diagonal_one, adj_diagonal]
  have hNaa : ∀ a, π (N a a) = 1 := fun a => by
    have e := congrFun (congrFun hNmap a) a
    simpa using e
  have hNu : ∀ a, IsUnit (N a a) := fun a => hπ _ (hNaa a)
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → R, w = fun a => (((hNu a).unit⁻¹ : Rˣ) : R) := ⟨_, rfl⟩
  have hw1 : ∀ a, w a * N a a = 1 := fun a => by
    rw [hw]
    exact (hNu a).val_inv_mul
  have hwu : ∀ a, IsUnit (w a) := fun a => by
    rw [hw]
    exact Units.isUnit _
  have hwπ : ∀ a, π (w a) = 1 := fun a => by
    have e := congrArg π (hw1 a)
    rw [map_mul, map_one, hNaa, mul_one] at e
    exact e
  obtain ⟨d, hd'⟩ : ∃ d : Fin 4 → R, d = fun a : Fin 4 => if (a : ℕ) < 2 then w a else 1 := ⟨_, rfl⟩
  have hdu : ∀ a, IsUnit (d a) := fun a => by
    rw [hd']
    dsimp only
    split_ifs
    · exact hwu a
    · exact isUnit_one
  have hdπ : ∀ a, π (d a) = 1 := fun a => by
    rw [hd']
    dsimp only
    split_ifs
    · exact hwπ a
    · exact map_one π
  have hkey : ∀ a, d a.rev * N a a * d a = 1 := by
    intro a
    rw [hd']
    dsimp only
    by_cases ha : (a : ℕ) < 2
    · have hr : ¬ ((a.rev : ℕ) < 2) := by
        rw [Fin.val_rev]
        omega
      rw [if_neg hr, if_pos ha, one_mul, mul_comm, hw1]
    · have hr : (a.rev : ℕ) < 2 := by
        rw [Fin.val_rev]
        have := a.isLt
        omega
      rw [if_pos hr, if_neg ha, mul_one, ← hdiag a, hw1]
  have hHu : IsUnit ((k : M4 R) * Matrix.diagonal d) :=
    k.isUnit.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr hdu))
  refine ⟨hHu.unit, ?_, ?_, ?_⟩
  · rw [IsUnit.unit_spec, ← mul_assoc, hk, mul_assoc, mul_assoc, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm _ _
  · rw [IsUnit.unit_spec]
    change π.mapMatrix ((k : M4 R) * Matrix.diagonal d) = 1
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hk1, one_mul,
      Matrix.diagonal_map (map_zero π)]
    simp only [hdπ]
    exact Matrix.diagonal_one
  · rw [IsUnit.unit_spec, IsGSp, adj_mul, adj_diagonal, one_smul]
    have e : Matrix.diagonal (fun i : Fin 4 => d i.rev) * adj (k : M4 R) * ((k : M4 R) * Matrix.diagonal d) =
        Matrix.diagonal (fun i : Fin 4 => d i.rev) * N * Matrix.diagonal d := by
      rw [hN]
      simp only [mul_assoc]
    rw [e]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      exact hkey a
    · rw [hoff a b hab, mul_zero, zero_mul]
end UpperTheory.V.Loc.SpFlag
