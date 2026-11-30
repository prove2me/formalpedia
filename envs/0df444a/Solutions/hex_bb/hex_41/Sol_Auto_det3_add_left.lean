-- Prove2me | solution 1 for Auto.det3_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:12:14.602074+00:00
-- url     : https://prove2.me/submissions/b2517780-ac92-418c-9a63-99e6f682f79d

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
theorem _root_.solution (u u' v w : EuclideanSpace ℝ (Fin 3)) :
    det3 (u + u') v w = det3 u v w + det3 u' v w := by
  simp only [det3, PiLp.add_apply]
  ring
end Auto
