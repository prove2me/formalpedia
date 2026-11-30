-- Prove2me | solution 1 for BN.sum_sq_sub_sum_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:16:25.392823+00:00
-- url     : https://prove2.me/submissions/6030460a-e2da-468c-87cd-6fc5aba5be65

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
import Theorems.hex_e0.hex_4c.Thm_BN_sum_sq_sub_sum_sq_le_finset

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hk : 1 ≤ Fintype.card ι) :
    (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 ≤
      (1 - 1 / (Fintype.card ι : ℝ)) * (∑ i, y i) ^ 2 :=
  sum_sq_sub_sum_sq_le_finset Finset.univ y hk
end BN
