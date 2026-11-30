-- Prove2me | solution 1 for Erdos654Proof.ypt_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T12:56:25.507989+00:00
-- url     : https://prove2.me/submissions/08912877-86a8-44eb-addc-d663e33e20c3

module
public import Mathlib
public import Definitions.hex_88.hex_2d.Def_Erdos654Palomar_Solution
public import Theorems.hex_40.hex_c5.Thm_Erdos654Proof_xpt_zero
public import Theorems.hex_49.hex_40.Thm_Erdos654Proof_xpt_one
public import Theorems.hex_1e.hex_87.Thm_Erdos654Proof_ypt_zero
public import Theorems.hex_70.hex_ad.Thm_Erdos654Proof_ypt_one
public import Theorems.hex_74.hex_ad.Thm_Erdos654Proof_yh_injective
attribute [local simp] Erdos654Proof.xpt_zero
attribute [local simp] Erdos654Proof.xpt_one
attribute [local simp] Erdos654Proof.ypt_zero
attribute [local simp] Erdos654Proof.ypt_one

set_option autoImplicit true
@[expose] public section
public section
open scoped EuclideanGeometry Finset
open Filter Finset EuclideanGeometry
open Erdos654Proof
namespace Erdos654Proof
theorem _root_.solution : Function.Injective ypt := by
  intro p q h
  have := congrArg (· 1) h
  simp only [ypt_one, add_left_inj, mul_eq_mul_left_iff, Int.cast_inj] at this
  exact yh_injective (this.resolve_right two_ne_zero)
end Erdos654Proof
