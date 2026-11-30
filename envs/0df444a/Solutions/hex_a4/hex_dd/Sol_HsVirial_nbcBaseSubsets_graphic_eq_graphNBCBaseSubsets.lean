-- Prove2me | solution 1 for HsVirial.nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:30.097551+00:00
-- url     : https://prove2.me/submissions/ba8e7d7b-7fbf-4850-a9db-82c543f71e23

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_83.hex_27.Thm_HsVirial_graphicMatroid_spanning_iff_graphSpanning
import Theorems.hex_b4.hex_03.Thm_HsVirial_graph_spanning_finset_eq_matroid_ground
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_77.hex_0b.Thm_HsVirial_graphicMatroid_indep_finset
import Theorems.hex_98.hex_97.Thm_HsVirial_graphicMatroid_isCircuit_iff_graphCircuit
import Theorems.hex_91.hex_ef.Thm_HsVirial_mem_nbcBaseSubsets
import Theorems.hex_57.hex_2b.Thm_HsVirial_nbcBase_isBase
attribute [local simp] HsVirial.graphicMatroid_ground



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    (G : SimpleGraph V) :
    nbcBaseSubsets (graphicMatroid G) = graphNBCBaseSubsets G := by
  classical
  ext A
  constructor
  · intro hA
    have hA' := mem_nbcBaseSubsets hA
    have hground : A ⊆ graphEdgeFinset G := by
      have hground' : A ⊆ matroidGround (graphicMatroid G) := by
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hA'.1).1
      rw [graph_spanning_finset_eq_matroid_ground (graphicMatroid_ground G)] at hground'
      exact hground'
    have hbase := nbcBase_isBase hA
    have hforest : IsGraphForest G A := by
      apply (graphicMatroid_indep_finset).mp
      exact hbase.indep
    have hspan : IsGraphSpanning G A :=
      (graphicMatroid_spanning_iff_graphSpanning hground).mp
        (mem_spanningSubsets hA'.1)
    have hgood : ¬IsGraphCircuitNBCBad G A := by
      intro hbad
      rcases hbad with ⟨e, C, hC, heC, hmax, hsub⟩
      have hcandidate : IsNBCandidate (graphicMatroid G) A e :=
        ⟨C, (graphicMatroid_isCircuit_iff_graphCircuit).mpr hC,
          heC, hmax, hsub⟩
      exact hA'.2 ⟨e, mem_nbcCandidates.mpr
        ⟨nbcCandidate_mem_ground hcandidate, hcandidate⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hground, hforest, hspan, hgood⟩
  · intro hA
    rcases Finset.mem_filter.mp hA with ⟨hground, hforest, hspan, hgood⟩
    have hground' : A ⊆ graphEdgeFinset G := Finset.mem_powerset.mp hground
    have hMspan : (graphicMatroid G).Spanning (A : Set (Sym2 V)) :=
      (graphicMatroid_spanning_iff_graphSpanning hground').mpr hspan
    have hspanSub : A ∈ spanningSubsets (graphicMatroid G) := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, hMspan⟩
      exact Finset.mem_powerset.mpr (by
        rw [graph_spanning_finset_eq_matroid_ground (graphicMatroid_ground G)]
        exact hground')
    have hnotbad : ¬IsNBCBad (graphicMatroid G) A := by
      intro hbad
      rcases hbad with ⟨e, he⟩
      have hcandidate := (mem_nbcCandidates.mp he).2
      rcases hcandidate with ⟨C, hC, heC, hmax, hsub⟩
      apply hgood
      exact ⟨e, C, (graphicMatroid_isCircuit_iff_graphCircuit).mp hC,
        heC, hmax, hsub⟩
    exact Finset.mem_filter.mpr ⟨hspanSub, hnotbad⟩
end HsVirial
