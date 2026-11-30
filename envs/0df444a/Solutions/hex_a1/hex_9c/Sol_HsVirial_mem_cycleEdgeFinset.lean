-- Prove2me | solution 1 for HsVirial.mem_cycleEdgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:50.939964+00:00
-- url     : https://prove2.me/submissions/9c76cf90-0886-4c4c-a63a-9e121361d365

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {v : V} {c : G.Walk v v} {e : Sym2 V} :
    e ∈ cycleEdgeFinset c ↔ e ∈ c.edges := by
  simp [cycleEdgeFinset]
end HsVirial
