-- Prove2me | solution 1 for GlobalTheory.tripleProduct_stable_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:03.208022+00:00
-- url     : https://prove2.me/submissions/cb99ff50-28df-4e51-8449-d494570168e6

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_48.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_TripleProductStableFlag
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {H C : Type} [Group H] [CommRing C] (I : Subgroup H) [I.Normal] (ρ : H →* GL (Fin 3) C) (ψ : Fin 3 → H →* Cˣ) (s₀ : H), s₀ ∈ I → (∀ a b, a ≠ b → IsUnit ((ψ a s₀ : C) - ψ b s₀)) → (ρ s₀ : Matrix (Fin 3) (Fin 3) C) = Matrix.diagonal (fun a => (ψ a s₀ : C)) → (∀ s : Fin 3 → H, (∀ a, s a ∈ I) → ((ρ (s 0) : Matrix (Fin 3) (Fin 3) C) - Matrix.scalar _ (ψ 0 (s 0) : C)) * ((ρ (s 1) : Matrix (Fin 3) (Fin 3) C) - Matrix.scalar _ (ψ 1 (s 1) : C)) * ((ρ (s 2) : Matrix (Fin 3) (Fin 3) C) - Matrix.scalar _ (ψ 2 (s 2) : C)) = 0) → (∀ g i j, j < i → (ρ g : Matrix (Fin 3) (Fin 3) C) i j = 0) ∧ ∀ s ∈ I, ∀ i, (ρ s : Matrix (Fin 3) (Fin 3) C) i i = ψ i s := by
  intro H C _ _ I _ ρ ψ s₀ hs₀ hu hD htrip
  have hdiag : ∀ c : C, (ρ s₀ : Matrix (Fin 3) (Fin 3) C) - Matrix.scalar _ c =
      Matrix.diagonal (fun a => (ψ a s₀ : C) - c) := by
    intro c
    rw [hD, Matrix.scalar_apply, Matrix.diagonal_sub]
  have hmid : ∀ s ∈ I, ∀ i j : Fin 3, i ≠ 0 → j ≠ 2 →
      (ρ s : Matrix (Fin 3) (Fin 3) C) i j = if i = j then (ψ 1 s : C) else 0 := by
    intro s hs i j hi hj
    have h := htrip ![s₀, s, s₀] (by intro a; fin_cases a <;> simp [hs, hs₀])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h
    rw [hdiag, hdiag] at h
    have h2 := congrArg (fun M => M i j) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply] at h2
    rw [(hu j 2 hj).mul_left_eq_zero, (hu i 0 hi).mul_right_eq_zero, sub_eq_zero] at h2
    exact h2
  have hfirst : ∀ s ∈ I, (ρ s : Matrix (Fin 3) (Fin 3) C) 0 0 = ψ 0 s := by
    intro s hs
    have h := htrip ![s, s₀, s₀] (by intro a; fin_cases a <;> simp [hs, hs₀])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h
    rw [hdiag, hdiag] at h
    have h2 := congrArg (fun M => M 0 0) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply] at h2
    rw [(hu 0 2 (by decide)).mul_left_eq_zero, (hu 0 1 (by decide)).mul_left_eq_zero, sub_eq_zero] at h2
    simpa using h2
  have hlast : ∀ s ∈ I, (ρ s : Matrix (Fin 3) (Fin 3) C) 2 2 = ψ 2 s := by
    intro s hs
    have h := htrip ![s₀, s₀, s] (by intro a; fin_cases a <;> simp [hs, hs₀])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h
    rw [hdiag, hdiag, Matrix.diagonal_mul_diagonal] at h
    have h2 := congrArg (fun M => M 2 2) h
    simp only [Matrix.diagonal_mul, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply] at h2
    rw [((hu 2 0 (by decide)).mul (hu 2 1 (by decide))).mul_right_eq_zero, sub_eq_zero] at h2
    simpa using h2
  refine ⟨fun g i j hji => ?_, fun s hs i => ?_⟩
  · have ht : g * s₀ * g⁻¹ ∈ I := ‹I.Normal›.conj_mem s₀ hs₀ g
    have hψ : ∀ a, (ψ a (g * s₀ * g⁻¹) : C) = ψ a s₀ := by
      intro a
      rw [map_mul, map_mul, map_inv, mul_comm (ψ a g), mul_inv_cancel_right]
    have hkey : (ρ (g * s₀ * g⁻¹) : Matrix (Fin 3) (Fin 3) C) * (ρ g : Matrix (Fin 3) (Fin 3) C) =
        (ρ g : Matrix (Fin 3) (Fin 3) C) * Matrix.diagonal (fun a => (ψ a s₀ : C)) := by
      rw [← hD, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    have e : ∀ i j : Fin 3, ((ρ (g * s₀ * g⁻¹) : Matrix (Fin 3) (Fin 3) C) * (ρ g : Matrix (Fin 3) (Fin 3) C)) i j =
        (ρ g : Matrix (Fin 3) (Fin 3) C) i j * (ψ j s₀ : C) := by
      intro i j
      rw [hkey, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at e
    have u10 := hmid _ ht 1 0 (by decide) (by decide)
    have u20 := hmid _ ht 2 0 (by decide) (by decide)
    have u21 := hmid _ ht 2 1 (by decide) (by decide)
    have u11 := hmid _ ht 1 1 (by decide) (by decide)
    have u22 := hlast _ ht
    simp only [if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 0),
      if_neg (by decide : (2 : Fin 3) ≠ 1), if_pos rfl, ite_true, hψ] at u10 u20 u21 u11 u22
    have p2 : ∀ j : Fin 3, j ≠ 2 → (ρ g : Matrix (Fin 3) (Fin 3) C) 2 j = 0 := by
      intro j hj
      have h := e 2 j
      rw [u20, u21, u22] at h
      have h' : (ρ g : Matrix (Fin 3) (Fin 3) C) 2 j * ((ψ j s₀ : C) - ψ 2 s₀) = 0 := by
        linear_combination -h
      exact ((hu j 2 hj).mul_left_eq_zero).mp h'
    have p10 : (ρ g : Matrix (Fin 3) (Fin 3) C) 1 0 = 0 := by
      have h := e 1 0
      rw [u10, u11, p2 0 (by decide)] at h
      have h' : (ρ g : Matrix (Fin 3) (Fin 3) C) 1 0 * ((ψ 0 s₀ : C) - ψ 1 s₀) = 0 := by
        linear_combination -h
      exact ((hu 0 1 (by decide)).mul_left_eq_zero).mp h'
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hji; decide)
      | exact p2 0 (by decide)
      | exact p2 1 (by decide)
      | exact p10
  · fin_cases i
    · exact hfirst s hs
    · simpa using hmid s hs 1 1 (by decide) (by decide)
    · exact hlast s hs
end GlobalTheory
