-- Prove2me | solution 1 for Auto.Qform_Phi_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:41:08.72648+00:00
-- url     : https://prove2.me/submissions/c1acef45-f5bd-4baa-8f07-de046d54ed3c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution (r t u r' t' u' : ℝ) :
    Qform (Phi r t u - Phi r' t' u') = -(r * r') * (t - t') ^ 2 + (r - r') * (u - u') := by
  simp only [Qform, Phi, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring
end Auto
