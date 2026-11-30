-- Prove2me | solution 1 for BN.ite_neg_sq_eq_min_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:07.414126+00:00
-- url     : https://prove2.me/submissions/dc560883-aad0-471c-b534-78062fbb505b

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution (x : ℝ) :
    (if x < 0 then x ^ 2 else 0) = (min x 0) ^ 2 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, min_eq_left h.le]
  · simp [h]
  · simp [h.not_gt, min_eq_right h.le]
end BN
