-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.psd_wcompress
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:21:17.10233+00:00
-- url     : https://prove2.me/submissions/506bf2c8-cb49-49f5-a3f1-4b83b2b8f52b

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
import Theorems.hex_64.hex_ac.Thm_Formalism_FourierDecayAlt_P_PBC_sum_sub_weight
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution {Z J : Type} [Fintype J] (P : Finset Z) (H : Z → Z → ℂ) (hH : TB.PSDOn P H)
    (Y : J → Finset Z) (a : J → Z → ℂ) (hY : ∀ j, Y j ⊆ P) :
    Matrix.PosSemidef (Matrix.of fun j k : J =>
      ∑ z ∈ Y j, ∑ z' ∈ Y k, star (a j z) * H z z' * a k z') := by
  let B : Matrix P J ℂ := Matrix.of fun x j => if (x : Z) ∈ Y j then a j x else 0
  have h := hH.conjTranspose_mul_mul_same B
  convert h using 1
  ext j k
  have inner : ∀ x : P, ∑ y : P, star (if (x : Z) ∈ Y j then a j x else 0) * H x y *
      (if (y : Z) ∈ Y k then a k y else 0) =
      (if (x : Z) ∈ Y j then star (a j x) else 0) * ∑ z' ∈ Y k, a k z' * H x z' := by
    intro x
    rw [← sum_sub_weight P Y hY a k (fun z' => H x z'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc]
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [inner]
  rw [sum_sub_weight P Y hY (fun j z => star (a j z)) j (fun z => ∑ z' ∈ Y k, a k z' * H z z')]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  ring
end Formalism.FourierDecayAlt.P.PBC
