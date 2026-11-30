-- Prove2me | solution 1 for Auto.det3_conePt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:47.056229+00:00
-- url     : https://prove2.me/submissions/b36a4e5c-9f5e-4caa-bc90-efa5c123c876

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
theorem _root_.solution (r₁ r₂ r₃ t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ) :
    det3 (conePt r₁ t₁ ε₁) (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃)
      = r₁ * r₂ * r₃ * D3 t₁ t₂ t₃ ε₁ ε₂ ε₃ := by
  simp only [det3, conePt, D3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring
end Auto
