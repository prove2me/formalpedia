-- Prove2me | solution 1 for BN.inner_ones_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:01:29.216192+00:00
-- url     : https://prove2.me/submissions/880d7384-0785-475c-bce4-c837c3fbfa6d

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_8e.hex_14.Thm_BN_inner_sum_right
import Theorems.hex_92.hex_9d.Thm_BN_inner_ones_vecMulVec_sub_single
import Theorems.hex_1c.hex_16.Thm_BN_inner_ones_hadamard_self
import Theorems.hex_d1.hex_19.Thm_BN_inner_add_right
import Theorems.hex_4b.hex_17.Thm_BN_inner_smul_right


set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) :
    inner (ones : Matrix n n ℝ) (M X) = inner X X := by
  unfold M
  rw [inner_add_right, inner_ones_hadamard_self, inner_sum_right]
  refine add_eq_left.mpr (Fintype.sum_eq_zero _ fun i ↦ ?_)
  rw [inner_sum_right]
  refine Fintype.sum_eq_zero _ fun j ↦ ?_
  rw [inner_smul_right, inner_ones_vecMulVec_sub_single, mul_zero]
end BN
