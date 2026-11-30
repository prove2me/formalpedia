-- Prove2me | solution 1 for HsVirial.graphicMatroid_spanning_iff_graphSpanning
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:50.376348+00:00
-- url     : https://prove2.me/submissions/5b363f02-867c-49a5-8453-9f5e92cd7164

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_bb.hex_78.Thm_HsVirial_edgeSet_fromEdgeSet_of_subset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_77.hex_0b.Thm_HsVirial_graphicMatroid_indep_finset
import Theorems.hex_08.hex_bf.Thm_HsVirial_graphicMatroid_isBase_iff_reachable_eq
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
omit [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdgeFinset G) :
    (graphicMatroid G).Spanning (A : Set (Sym2 V)) ↔
      IsGraphSpanning G A := by
  classical
  constructor
  · intro hspan
    rcases (Matroid.spanning_iff_exists_isBase_subset'.mp hspan) with
      ⟨⟨B, hB, hBA⟩, hBground⟩
    let BF : Finset (Sym2 V) := (Set.toFinite B).toFinset
    have hBF : (BF : Set (Sym2 V)) = B := by
      exact (Set.toFinite B).coe_toFinset
    have hBFA : BF ⊆ A := by
      intro e he
      apply hBA
      have he' : e ∈ (Set.toFinite B).toFinset := by
        simpa [BF] using he
      exact (Set.toFinite B).mem_toFinset.mp he'
    have hBFind : (graphicMatroid G).Indep (BF : Set (Sym2 V)) := by
      rw [hBF]
      exact hB.indep
    have hBFforest : IsGraphForest G BF :=
      (graphicMatroid_indep_finset).mp hBFind
    have hBFbase : (graphicMatroid G).IsBase (BF : Set (Sym2 V)) := by
      rw [hBF]
      exact hB
    have hBFreach :=
      (graphicMatroid_isBase_iff_reachable_eq hBFforest).mp hBFbase
    have hBFAgraph :
        SimpleGraph.fromEdgeSet (BF : Set (Sym2 V)) ≤
          SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) := by
      apply SimpleGraph.fromEdgeSet_mono
      intro e he
      exact hBFA (by simpa using he)
    have hAG : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G := by
      apply (SimpleGraph.fromEdgeSet_le G).mpr
      intro e he
      exact mem_graphEdgeFinset.mp (hA (by simpa using he.1))
    ext u v
    constructor
    · intro huv
      exact huv.mono hAG
    · intro huv
      have huvBF :
          (SimpleGraph.fromEdgeSet (BF : Set (Sym2 V))).Reachable u v := by
        rw [hBFreach]
        exact huv
      exact huvBF.mono hBFAgraph
  · intro hspan
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
    obtain ⟨F, hFH, hFacyc, hFreach⟩ := H.exists_isAcyclic_reachable_eq_le
    let B : Finset (Sym2 V) := graphEdgeFinset F
    have hAedge : (A : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact mem_graphEdgeFinset.mp (hA (by simpa using he))
    have hBFset : (B : Set (Sym2 V)) = F.edgeSet := by
      exact coe_graphEdgeFinset F
    have hBA : B ⊆ A := by
      intro e he
      have heF : e ∈ F.edgeSet := by simpa [B] using he
      have heH : e ∈ H.edgeSet := SimpleGraph.edgeSet_mono hFH heF
      rw [show H.edgeSet = (A : Set (Sym2 V)) by
        simpa [H] using (edgeSet_fromEdgeSet_of_subset hAedge)] at heH
      exact by simpa using heH
    have hBground : B ⊆ graphEdgeFinset G := hBA.trans hA
    have hBgroundSet : (B : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact mem_graphEdgeFinset.mp (hBground (by simpa using he))
    have hBgraph :
        SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) = F := by
      rw [hBFset]
      exact SimpleGraph.fromEdgeSet_edgeSet F
    have hBforest : IsGraphForest G B := by
      refine ⟨hBgroundSet, ?_⟩
      rw [hBgraph]
      exact hFacyc
    have hBreach :
        (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Reachable = G.Reachable := by
      rw [hBgraph, hFreach]
      exact hspan
    have hBbase : (graphicMatroid G).IsBase (B : Set (Sym2 V)) :=
      (graphicMatroid_isBase_iff_reachable_eq hBforest).mpr hBreach
    have hAgroundM : (A : Set (Sym2 V)) ⊆ (graphicMatroid G).E := by
      rw [graphicMatroid_ground]
      exact hAedge
    exact hBbase.spanning.superset (hT := hAgroundM) (by
       intro e he
       exact hBA (by simpa using he))
end HsVirial
