-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereTreeDifferenceRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:33.980881+00:00
-- url     : https://prove2.me/submissions/6bac3021-910b-444b-8b3c-29042a06e703

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_f8.hex_05.Thm_HsVirial_continuous_hardSpherePosition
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
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurableSet (hardSphereTreeDifferenceRegion hT) := by
  rw [show hardSphereTreeDifferenceRegion hT =
      ⋂ i : Fin (k - 1), {r : HardSphereConfiguration k 3 |
        hardSphereTreeDifference hT r i ∈ ball 0 1} by
    ext r
    simp [hardSphereTreeDifferenceRegion]]
  exact MeasurableSet.iInter (fun i => by
    change MeasurableSet ((fun r : HardSphereConfiguration k 3 =>
      hardSphereTreeDifference hT r i) ⁻¹' ball 0 1)
    apply MeasurableSet.preimage measurableSet_ball
    exact ((continuous_hardSpherePosition
      (k := k) (d := 3) (hardSphereFreeParticleIndex i)).sub
      (continuous_hardSpherePosition
        (k := k) (d := 3) (hardSphereTreeParent hT i))).measurable)
end HsVirial
