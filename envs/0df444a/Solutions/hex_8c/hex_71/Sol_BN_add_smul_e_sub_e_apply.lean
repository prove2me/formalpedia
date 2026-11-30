-- Prove2me | solution 1 for BN.add_smul_e_sub_e_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:23:46.693408+00:00
-- url     : https://prove2.me/submissions/5e7333a7-63e9-4126-a8dc-f984b4abe022

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V]
namespace BN
theorem _root_.solution {i j : V} (hne : i ≠ j) (y : V → ℝ) (t : ℝ) (k : V) :
    (y + t • (e i - e j)) k =
      if k = i then y i + t else if k = j then y j - t else y k := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [sub_single_apply hne]
  split_ifs with hki hkj
  · subst hki; ring
  · subst hkj; ring
  · simp
end BN
