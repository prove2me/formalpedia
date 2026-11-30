-- Prove2me | solution 1 for BN.inner_ones_vecMulVec_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:54:28.436813+00:00
-- url     : https://prove2.me/submissions/aed2d91b-737c-4221-a495-e8afe1617bde

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_a7.hex_09.Thm_BN_isSymm_ones
import Theorems.hex_5b.hex_29.Thm_BN_inner_vecMulVec_sub_single
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [LinearOrder n]
namespace BN
theorem _root_.solution (i j : n) :
    inner (ones : Matrix n n ℝ) (vecMulVec (e i - e j) (e i - e j)) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [sub_self, inner]
  · rw [inner_vecMulVec_sub_single isSymm_ones hij]
    simp [ones]; norm_num
end BN
