-- Prove2me | solution 1 for Auto.psi_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:50:38.51497+00:00
-- url     : https://prove2.me/submissions/e29beafe-4b68-4d21-910d-22ee00f8dc7d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_3c.hex_e4.Thm_Auto_chi_eq_one

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {x : ℝ} (hx : 0 < x) : psi x = eta x - eta (2 * x) := by
  rcases le_or_gt x (1 / 2) with hle | hgt
  · rw [psi, eta_sub_eta_two_eq_zero (by rw [abs_le]; constructor <;> linarith), mul_zero]
  · rw [psi, chi_eq_one hgt.le, one_mul]
end Auto
