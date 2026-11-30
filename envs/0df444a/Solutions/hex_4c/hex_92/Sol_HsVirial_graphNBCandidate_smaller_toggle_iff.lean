-- Prove2me | solution 1 for HsVirial.graphNBCandidate_smaller_toggle_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:00.68946+00:00
-- url     : https://prove2.me/submissions/1ce8fd61-24f7-4996-b840-eb25b1c83193

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_04.hex_22.Thm_HsVirial_graphEdgeLT_not_graphEdgeLE
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {e f : Sym2 V} (hfe : graphEdgeLT f e) :
    IsGraphNBCandidate G (toggleEdge A e) f ↔ IsGraphNBCandidate G A f := by
  constructor
  · intro h
    rcases h with ⟨C, hC, hfC, hmax, hsub⟩
    refine ⟨C, hC, hfC, hmax, ?_⟩
    intro x hx
    have hxe : x ≠ e := by
      intro hxe
      subst x
      have heC : e ∈ C := Finset.mem_of_mem_erase hx
      have hle : graphEdgeLE e f := hmax e heC
      exact (graphEdgeLT_not_graphEdgeLE hfe) hle
    have hxt : x ∈ toggleEdge A e := hsub hx
    by_cases heA : e ∈ A
    · simpa [toggleEdge, heA, hxe] using hxt
    · rcases (by simpa [toggleEdge, heA] using hxt) with hxeq | hxa
      · exact (False.elim (hxe hxeq))
      · exact hxa
  · intro h
    rcases h with ⟨C, hC, hfC, hmax, hsub⟩
    refine ⟨C, hC, hfC, hmax, ?_⟩
    intro x hx
    have hxA : x ∈ A := hsub hx
    have hxe : x ≠ e := by
      intro hxe
      subst x
      have heC : e ∈ C := Finset.mem_of_mem_erase hx
      have hle : graphEdgeLE e f := hmax e heC
      exact (graphEdgeLT_not_graphEdgeLE hfe) hle
    by_cases heA : e ∈ A
    · simp [toggleEdge, heA, hxe, hxA]
    · simp [toggleEdge, heA, hxA]
end HsVirial
