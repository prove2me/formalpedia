-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_mem_separatedPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:13.655567+00:00
-- url     : https://prove2.me/submissions/1e51d387-b6a9-4898-ac07-df565c195d5e

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_b4.hex_9e.Thm_HsVirial_hardSphere_nbc_region_excludes_fork_chord
import Theorems.hex_d9.hex_35.Thm_HsVirial_hardSphere_nbc_region_subset_tree_region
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
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k : Nat} [NeZero k] {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := 3)) T)
    (hf : hardSphereFork T a b c) :
    hardSphereForkRelativePair r a b c ∈ hardSphereSeparatedPairRegion := by
  have htree := hardSphere_nbc_region_subset_tree_region hr
  have habactive := htree (s(a, b)) hf.2.2.1
  have hacactive := htree (s(a, c)) hf.2.2.2
  rw [hardSphereActiveExact_mk] at habactive hacactive
  have habnorm : ‖hardSpherePosition r b - hardSpherePosition r a‖ < (1 : ℝ) := by
    rw [norm_sub_rev]
    exact of_decide_eq_true habactive
  have hacnorm : ‖hardSpherePosition r c - hardSpherePosition r a‖ < (1 : ℝ) := by
    rw [norm_sub_rev]
    exact of_decide_eq_true hacactive
  have hbcnot : ¬ ‖hardSpherePosition r b - hardSpherePosition r c‖ < (1 : ℝ) := by
    intro hbc
    exact hardSphere_nbc_region_excludes_fork_chord r hr hf hbc
  rw [hardSphereForkRelativePair, hardSphereSeparatedPairRegion]
  simp only [Set.mem_setOf_eq]
  rw [show (hardSpherePosition r b - hardSpherePosition r a) -
      (hardSpherePosition r c - hardSpherePosition r a) =
      hardSpherePosition r b - hardSpherePosition r c by abel]
  refine ⟨?_, ?_, le_of_not_gt hbcnot⟩
  · rw [mem_ball_iff_norm]
    simpa [sub_zero] using habnorm
  · rw [mem_ball_iff_norm]
    simpa [sub_zero] using hacnorm
end HsVirial
