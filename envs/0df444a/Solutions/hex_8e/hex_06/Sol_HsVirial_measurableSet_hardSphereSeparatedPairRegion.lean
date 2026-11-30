-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereSeparatedPairRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:21.694577+00:00
-- url     : https://prove2.me/submissions/361c358f-5bfa-48c0-9307-c98a26fb4d60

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
theorem _root_.solution :
    MeasurableSet hardSphereSeparatedPairRegion := by
  unfold hardSphereSeparatedPairRegion
  rw [show {p : HSPosition 3 × HSPosition 3 |
      p.1 ∈ ball (0 : HSPosition 3) 1 ∧
        p.2 ∈ ball (0 : HSPosition 3) 1 ∧
        1 ≤ ‖p.1 - p.2‖} =
      (Prod.fst ⁻¹' ball (0 : HSPosition 3) 1) ∩
      (Prod.snd ⁻¹' ball (0 : HSPosition 3) 1) ∩
        ((fun p : HSPosition 3 × HSPosition 3 => ‖p.1 - p.2‖) ⁻¹' Ici 1) by
    ext p
    simp [Set.mem_setOf_eq, and_assoc]
  ]
  have hfst : MeasurableSet
      (Prod.fst ⁻¹' ball (0 : HSPosition 3) 1) :=
    MeasurableSet.preimage
      (measurableSet_ball : MeasurableSet (ball (0 : HSPosition 3) 1))
      (measurable_fst : Measurable (fun p : HSPosition 3 × HSPosition 3 => p.1))
  have hsnd : MeasurableSet
      (Prod.snd ⁻¹' ball (0 : HSPosition 3) 1) :=
    MeasurableSet.preimage
      (measurableSet_ball : MeasurableSet (ball (0 : HSPosition 3) 1))
      (measurable_snd : Measurable (fun p : HSPosition 3 × HSPosition 3 => p.2))
  have hnorm : MeasurableSet
      ((fun p : HSPosition 3 × HSPosition 3 => ‖p.1 - p.2‖) ⁻¹' Ici 1) :=
    MeasurableSet.preimage measurableSet_Ici
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
  exact (hfst.inter hsnd).inter hnorm
end HsVirial
