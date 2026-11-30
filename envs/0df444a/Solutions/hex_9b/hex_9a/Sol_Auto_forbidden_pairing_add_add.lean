-- Prove2me | solution 1 for Auto.forbidden_pairing_add_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:20:19.39242+00:00
-- url     : https://prove2.me/submissions/e900a217-d85e-47c1-b1d8-3b005780a0f2

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_bb.hex_41.Thm_Auto_det3_add_left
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
theorem _root_.solution {ξ₁ ξ₂ ξ₃ ξ₄ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < det3 ξ₁ ξ₃ ξ₄) (h₂ : 0 < det3 ξ₂ ξ₃ ξ₄) :
    ξ₁ + ξ₂ ≠ ξ₃ + ξ₄ := by
  intro hcon
  have h := congrArg (fun v ↦ det3 v ξ₃ ξ₄) hcon
  simp only [det3_add_left, det3_self_fst_snd, det3_self_fst_trd, add_zero] at h
  linarith
end Auto
