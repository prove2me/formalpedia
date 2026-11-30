-- Prove2me | solution 1 for BN.laplacianCoeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:30:21.842013+00:00
-- url     : https://prove2.me/submissions/c2cd4a7a-59f9-48aa-80d3-ba6e4f9562a4

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic

set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) (i j : n) :
    0 ≤ laplacianCoeff X i j := by
  unfold laplacianCoeff
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl
end BN
