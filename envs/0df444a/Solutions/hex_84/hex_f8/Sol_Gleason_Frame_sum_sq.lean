-- Prove2me | solution 1 for Gleason.Frame.sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:17:33.688292+00:00
-- url     : https://prove2.me/submissions/d199e640-e43e-42fd-80e4-cb5b566c6b1c

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_33.hex_6d.Thm_Gleason_Frame_orthonormal
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, s⟫_ℝ ^ 2 + ⟪q, s⟫_ℝ ^ 2 + ⟪r, s⟫_ℝ ^ 2 = ‖s‖ ^ 2 := by
  have h := (orthonormalBasisOfTriple F.orthonormal).sum_inner_mul_inner s s
  simp only [coe_orthonormalBasisOfTriple, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    real_inner_self_eq_norm_sq] at h
  rw [← h, real_inner_comm s p, real_inner_comm s q, real_inner_comm s r]
  ring
end Gleason.Frame
