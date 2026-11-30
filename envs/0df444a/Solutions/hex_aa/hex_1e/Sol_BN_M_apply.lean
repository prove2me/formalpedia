-- Prove2me | solution 1 for BN.M_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:19:20.85205+00:00
-- url     : https://prove2.me/submissions/b791a56b-a8f0-4717-8764-2bae1934ee60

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
theorem _root_.solution (X : Matrix n n ℝ) (a b : n) :
    M X a b =
      X a b * X a b +
        ∑ i, ∑ j, laplacianCoeff X i j *
          vecMulVec (e i - e j) (e i - e j) a b := by
  simp [M, hadamard_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
end BN
