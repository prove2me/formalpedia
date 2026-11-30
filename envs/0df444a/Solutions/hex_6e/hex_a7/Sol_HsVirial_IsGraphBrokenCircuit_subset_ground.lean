-- Prove2me | solution 1 for HsVirial.IsGraphBrokenCircuit.subset_ground
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:31.183675+00:00
-- url     : https://prove2.me/submissions/03ab6f53-254a-487a-9922-30d29e1d1915

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_22.hex_6a.Thm_HsVirial_IsGraphCycle_subset_ground

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
namespace IsGraphBrokenCircuit
theorem _root_.solution {G : SimpleGraph V} {B : Finset (Sym2 V)}
    (hB : IsGraphBrokenCircuit G B) : B ⊆ graphEdgeFinset G := by
  rcases hB with ⟨C, e, hC, heC, hmax, rfl⟩
  intro f hf
  exact hC.subset_ground (Finset.mem_of_mem_erase hf)
end IsGraphBrokenCircuit
end HsVirial
