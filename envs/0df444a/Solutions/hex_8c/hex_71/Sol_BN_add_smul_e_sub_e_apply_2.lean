-- Prove2me | solution 2 for BN.add_smul_e_sub_e_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T03:54:39.170132+00:00
-- url     : https://prove2.me/submissions/b02e8d44-75b6-4165-9370-67c73b48306a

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
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V]

theorem solution {i j : V} (hne : i ≠ j) (y : V → ℝ) (t : ℝ) (k : V) :
    (y + t • (e i - e j)) k =
      if k = i then y i + t else if k = j then y j - t else y k := by
  by_cases hki : k = i
  · subst hki; simp [e, Pi.single_apply, hne]
  · by_cases hkj : k = j
    · subst hkj; simp [e, hki]; ring
    · simp [e, Pi.single_apply, hki, hkj]

