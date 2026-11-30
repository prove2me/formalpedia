-- Prove2me | solution 1 for HsVirial.graphicMatroid_isCircuit_iff_graphCircuit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:22.749137+00:00
-- url     : https://prove2.me/submissions/7fd93da8-7712-41d2-820d-76c61066ced0

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_77.hex_0b.Thm_HsVirial_graphicMatroid_indep_finset
import Theorems.hex_6e.hex_a7.Thm_HsVirial_IsGraphBrokenCircuit_subset_ground
import Theorems.hex_22.hex_6a.Thm_HsVirial_IsGraphCycle_subset_ground
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.graphicMatroid_ground

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {C : Finset (Sym2 V)} :
    (graphicMatroid G).IsCircuit (C : Set (Sym2 V)) ↔
      IsGraphCircuit G C := by
  classical
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rintro ⟨hdep, hind⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have heM : e ∈ (graphicMatroid G).E :=
        hdep.subset_ground (by simpa using he)
      simpa [graphicMatroid_ground] using heM
    · intro hforest
      exact hdep.not_indep ((graphicMatroid_indep_finset).mpr hforest)
    · intro e he
      apply (graphicMatroid_indep_finset).mp
      simpa only [Finset.coe_erase] using hind e (by simpa using he)
  · rintro ⟨hCground, hdep, hmin⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro hI
        exact hdep ((graphicMatroid_indep_finset).mp hI)
      · intro x hx
        have hxG : x ∈ G.edgeSet :=
          mem_graphEdgeFinset.mp (hCground (by simpa using hx))
        simpa [graphicMatroid_ground] using hxG
    · intro e he
      have hi : (graphicMatroid G).Indep
          ((C.erase e : Finset (Sym2 V)) : Set (Sym2 V)) :=
        (graphicMatroid_indep_finset).mpr (hmin e he)
      simpa only [Finset.coe_erase] using hi
end HsVirial
