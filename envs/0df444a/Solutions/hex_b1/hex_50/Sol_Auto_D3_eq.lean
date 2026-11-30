-- Prove2me | solution 1 for Auto.D3_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:16:37.995129+00:00
-- url     : https://prove2.me/submissions/ba6518cc-f989-4a3e-a802-a45e5cfb86d5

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
theorem _root_.solution (t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ) :
    D3 t₁ t₂ t₃ ε₁ ε₂ ε₃
      = (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁)
        + ε₁ * (t₃ - t₂) - ε₂ * (t₃ - t₁) + ε₃ * (t₂ - t₁) := by
  simp only [D3, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring
end Auto
