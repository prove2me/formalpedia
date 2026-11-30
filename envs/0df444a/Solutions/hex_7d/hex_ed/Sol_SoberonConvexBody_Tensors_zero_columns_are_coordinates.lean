-- Prove2me | solution 1 for SoberonConvexBody.Tensors.zero_columns_are_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:26.562347+00:00
-- url     : https://prove2.me/submissions/2f01c079-98c3-431b-8c5e-ce22d72d891f

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_44.hex_98.Thm_SoberonConvexBody_Tensors_mForm_smul_left
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_26.hex_7d.Thm_SoberonConvexBody_Tensors_inner_mOperator
import Theorems.hex_ed.hex_23.Thm_SoberonConvexBody_Tensors_IsONFrame_ext_inner
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_03.hex_4e.Thm_SoberonConvexBody_Tensors_cubic_unperturbed_zero
import Theorems.hex_e4.hex_d7.Thm_SoberonConvexBody_Tensors_zero_has_unique_active
import Theorems.hex_f1.hex_aa.Thm_SoberonConvexBody_Tensors_diagonal_unit_is_coordinate
import Theorems.hex_af.hex_50.Thm_SoberonConvexBody_Tensors_unique_active_column
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    forall i : Fin 4, ∃ k : Fin 4,
      q i = q i k • coordinateVector k ∧ (q i k)^2 = 1 := by
  obtain ⟨j, hc, hrest⟩ := zero_has_unique_active q hq hz
  obtain ⟨hqj, hsqj⟩ := unique_active_column q hq j hrest
  intro i
  by_cases hij : i = j
  · subst i
    exact ⟨0, hqj, hsqj⟩
  · have hi0 := hrest i hij
    let lam : Real := mForm (q i) (q i)
    let v : Real := q i 1 + q i 2 + q i 3
    have he : mOperator (q i) = lam • q i + v • coordinateVector 0 := by
      apply hq.ext_inner
      intro k
      rw [inner_mOperator, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_coordinateVector_right, hq k i]
      by_cases hki : k = i
      · subst k
        simp [lam, hi0]
      · by_cases hkj : k = j
        · subst k
          have hmf : mForm (q j) (q i) = q j 0 * v := by
            rw [hqj, mForm_smul_left]
            simp [mForm, v]
          rw [hmf, if_neg hki]
          ring
        · have hrel := cubic_unperturbed_zero q hz j k i
            (Ne.symm hkj) (Ne.symm hij) hki
          simp only [hrest k hkj, hi0, zero_mul, add_zero] at hrel
          have hm : mForm (q k) (q i) = 0 := (mul_eq_zero.mp hrel).resolve_left hc
          simp [hki, hrest k hkj, hm]
    have e1 := congrArg (fun x : E4 => x 1) he
    have e2 := congrArg (fun x : E4 => x 2) he
    have e3 := congrArg (fun x : E4 => x 3) he
    simp [mOperator, PiLp.toLp_apply, hi0] at e1 e2 e3
    have h1 : (lam - 1) * q i 1 = 0 := by nlinarith [e1]
    have h2 : (lam - 2) * q i 2 = 0 := by
      rcases e2 with hlam | hz2
      · rw [← hlam]; ring
      · simp [hz2]
    have h3 : (lam - 4) * q i 3 = 0 := by
      rcases e3 with hlam | hz3
      · rw [← hlam]; ring
      · simp [hz3]
    exact diagonal_unit_is_coordinate (q i) lam hi0 (hq.norm_eq_one i) h1 h2 h3
end SoberonConvexBody.Tensors
