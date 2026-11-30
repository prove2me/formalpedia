-- Prove2me | solution 1 for HsVirial.hardSphereTreeRegion_eq_flatDifferencePreimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:17.619145+00:00
-- url     : https://prove2.me/submissions/598b91cc-5048-4646-812d-8161d90108af

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_11.hex_d9.Thm_HsVirial_hardSphereTreeParentEdgeFinset_eq
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_92.hex_47.Thm_HsVirial_hardSphereTreeDifferenceFlatBlock_eq
import Theorems.hex_75.hex_03.Thm_HsVirial_hardSphereTreeRegion_subset_flatDifferencePreimage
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
    hardSphereTreeRegion T =
      (fun r => hardSphereTreeFlatDifferenceLinearMap hT
        (hardSphereCoordinateEquiv k r)) ⁻¹'
        hardSphereFlatProductBallRegion (k - 1) := by
  apply Set.Subset.antisymm
  · exact hardSphereTreeRegion_subset_flatDifferencePreimage hT
  · intro r hr
    change ∀ e ∈ T, hardSphereActiveExact r e = true
    intro e he
    have he' : e ∈ hardSphereTreeParentEdgeFinset hT := by
      rw [hardSphereTreeParentEdgeFinset_eq hT]
      exact he
    rcases Finset.mem_image.mp he' with ⟨i, hi, hiedge⟩
    have hblock : (fun a =>
        hardSphereTreeFlatDifferenceLinearMap hT
          (hardSphereCoordinateEquiv k r) (i, a)) =
        (fun a => hardSphereTreeDifference hT r i a) :=
      hardSphereTreeDifferenceFlatBlock_eq hT r i
    change hardSphereTreeFlatDifferenceLinearMap hT
        (hardSphereCoordinateEquiv k r) ∈
      hardSphereFlatProductBallRegion (k - 1) at hr
    have hball : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSphereTreeFlatDifferenceLinearMap hT
          (hardSphereCoordinateEquiv k r) (i, a)) ∈
        Metric.ball (0 : HSPosition 3) 1 := hr i
    have hnorm' : ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSphereTreeFlatDifferenceLinearMap hT
          (hardSphereCoordinateEquiv k r) (i, a))‖ < (1 : ℝ) := by
      simpa [mem_ball_iff_norm] using hball
    have hnorm : ‖hardSphereTreeDifference hT r i‖ < (1 : ℝ) := by
      rw [hblock] at hnorm'
      simpa using hnorm'
    rw [← hiedge]
    change hardSphereActiveExact r
      s(hardSphereTreeParent hT i, hardSphereFreeParticleIndex i) = true
    rw [hardSphereActiveExact_mk]
    have hnorm_rev : ‖hardSpherePosition r
        (hardSphereTreeParent hT i) -
        hardSpherePosition r (hardSphereFreeParticleIndex i)‖ < (1 : ℝ) := by
      simpa [hardSphereTreeDifference, norm_sub_rev] using hnorm
    exact decide_eq_true_eq.mpr hnorm_rev
end HsVirial
