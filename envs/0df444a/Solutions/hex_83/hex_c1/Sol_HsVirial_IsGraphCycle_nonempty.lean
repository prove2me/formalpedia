-- Prove2me | solution 1 for HsVirial.IsGraphCycle.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:08.271646+00:00
-- url     : https://prove2.me/submissions/2c292871-2653-4b52-bcf2-776d2a53f273

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_81.hex_61.Thm_HsVirial_cycleEdgeFinset_nonempty

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]
namespace HsVirial
namespace IsGraphCycle
theorem _root_.solution {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsGraphCycle G C) : C.Nonempty := by
  rcases hC with ⟨v, c, hc, rfl⟩
  exact cycleEdgeFinset_nonempty hc
end IsGraphCycle
end HsVirial
