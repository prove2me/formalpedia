-- Prove2me | solution 1 for Lean4LPD.rot_neg_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:13:45.791274+00:00
-- url     : https://prove2.me/submissions/c0523247-5054-4007-ab3c-a5e79435ad21

module
public import Mathlib.Topology.Instances.Matrix
public import Definitions.hex_1a.hex_b2.Def_LeanPool_LowWeightPauliDynamics_Rotation
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Definitions.hex_db.hex_80.Def_LeanPool_LowWeightPauliDynamics_RotationExp
public import Theorems.hex_47.hex_42.Thm_Lean4LPD_rot_eq_exp
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_39.hex_d3.Thm_Lean4LPD_PauliString_toMatrix_one
public import Theorems.hex_7a.hex_91.Thm_Lean4LPD_PauliString_toMatrix_phaseMul
public import Theorems.hex_31.hex_88.Thm_Lean4LPD_conj_negOnePow
public import Theorems.hex_7e.hex_2e.Thm_Lean4LPD_iPow_signPhase
public import Theorems.hex_06.hex_81.Thm_Lean4LPD_iPow_two
public import Theorems.hex_01.hex_70.Thm_Lean4LPD_negOnePow_mul_self
public import Theorems.hex_8c.hex_c0.Thm_Lean4LPD_negOnePow_one
public import Theorems.hex_ab.hex_8e.Thm_Lean4LPD_negOnePow_zero
public import Theorems.hex_31.hex_9d.Thm_Lean4LPD_star_negOnePow
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.toMatrix_one
attribute [local simp] Lean4LPD.PauliString.toMatrix_phaseMul
attribute [local simp] Lean4LPD.conj_negOnePow
attribute [local simp] Lean4LPD.iPow_signPhase
attribute [local simp] Lean4LPD.iPow_two
attribute [local simp] Lean4LPD.negOnePow_mul_self
attribute [local simp] Lean4LPD.negOnePow_one
attribute [local simp] Lean4LPD.negOnePow_zero
attribute [local simp] Lean4LPD.star_negOnePow



set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open scoped Nat
variable {A : Type*} [Ring A] [Algebra ℂ A] {G P : A}
variable [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℂ A] [T2Space A]
namespace Lean4LPD
theorem _root_.solution (hG : G * G = 1) (θ : ℝ) :
    rot G (-θ) = NormedSpace.exp ((-Complex.I * (θ / 2 : ℝ)) • G) := by
  simpa only [neg_div, Complex.ofReal_neg, mul_neg, neg_mul] using rot_eq_exp hG (-θ)
end Lean4LPD
