-- Prove2me | solution 1 for BN.inner_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:43.280054+00:00
-- url     : https://prove2.me/submissions/fcef1e2d-6fb5-447f-bc2b-d72cf870b0d5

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
omit [DecidableEq n] [LinearOrder n]
namespace BN
theorem _root_.solution {ι : Type*} (B : Matrix n n ℝ) (s : Finset ι)
    (f : ι → Matrix n n ℝ) :
    inner B (∑ i ∈ s, f i) = ∑ i ∈ s, inner B (f i) := by
  simp [inner, mul_sum, trace_sum]
end BN
