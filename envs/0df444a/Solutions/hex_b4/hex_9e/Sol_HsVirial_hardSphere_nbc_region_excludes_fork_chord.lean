-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_excludes_fork_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:29.954595+00:00
-- url     : https://prove2.me/submissions/83f4367d-f633-4940-834c-b398fec65d5d

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Theorems.hex_3d.hex_90.Thm_HsVirial_hardSphereEdgeLE_fork_chord
import Theorems.hex_17.hex_aa.Thm_HsVirial_hardSphereEdgeLE_fork_member
import Theorems.hex_3a.hex_06.Thm_HsVirial_isGraphTriangleCircuit
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_15.hex_60.Thm_HsVirial_edgeSet_overlapGraph
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k : Nat} [NeZero k] (r : HardSphereConfiguration k 3)
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := 3)) T)
    (hf : hardSphereFork T a b c)
    (hbc : ‖hardSpherePosition r b - hardSpherePosition r c‖ < (1 : ℝ)) :
    False := by
  change IsExplicitNBCTree (overlapGraph (hardSphereActiveExact r)) T at hr
  have hforest := hr.1
  have hab : a ≠ b := ne_of_lt hf.1
  have hbcne : b ≠ c := ne_of_lt hf.2.1
  have hac : a ≠ c := ne_of_lt (lt_trans hf.1 hf.2.1)
  have habG : s(a, b) ∈ (overlapGraph (hardSphereActiveExact r)).edgeSet := by
    apply hforest.1
    simpa using hf.2.2.1
  have hacG : s(a, c) ∈ (overlapGraph (hardSphereActiveExact r)).edgeSet := by
    apply hforest.1
    simpa using hf.2.2.2
  have hbcG : s(b, c) ∈ (overlapGraph (hardSphereActiveExact r)).edgeSet := by
    rw [edgeSet_overlapGraph]
    simp only [Finset.mem_coe, activeEdgeFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · apply mem_graphEdgeFinset.mpr
      simp [hbcne]
    · rw [hardSphereActiveExact_mk, decide_eq_true_eq]
      exact hbc
  let C : Finset (Sym2 (Fin k)) := {s(a, b), s(a, c), s(b, c)}
  have hC : IsGraphCircuit (overlapGraph (hardSphereActiveExact r)) C := by
    simpa [C] using isGraphTriangleCircuit hab hac hbcne habG hacG hbcG
  have hmax : ∀ e ∈ C, graphEdgeLE e s(b, c) := by
    intro e he
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hardSphereEdgeLE_fork_chord hf.1 hf.2.1
    · exact hardSphereEdgeLE_fork_member hf.1 hf.2.1
    · simp [graphEdgeLE]
  have hsub : ((C.erase s(b, c) : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))) ⊆
      (T : Set (Sym2 (Fin k))) := by
    intro e he
    have heC : e ∈ C := Finset.mem_of_mem_erase he
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at heC
    rcases heC with rfl | rfl | rfl
    · exact hf.2.2.1
    · exact hf.2.2.2
    · simp at he
  apply hr.2.2
  exact ⟨s(b, c), C, hC, by simp [C], hmax, hsub⟩
end HsVirial
