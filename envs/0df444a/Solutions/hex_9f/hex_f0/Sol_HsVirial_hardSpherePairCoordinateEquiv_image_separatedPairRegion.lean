-- Prove2me | solution 1 for HsVirial.hardSpherePairCoordinateEquiv_image_separatedPairRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:51.252135+00:00
-- url     : https://prove2.me/submissions/35d8ec3a-9002-409e-b1a2-5eaedd0991e6

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_25.hex_06.Thm_HsVirial_hardSpherePairCoordinate_block_zero
import Theorems.hex_a0.hex_5b.Thm_HsVirial_hardSpherePairCoordinate_block_one
import Theorems.hex_53.hex_21.Thm_HsVirial_hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion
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
    hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion =
      hardSphereSeparatedPairFlatRegion := by
  apply Set.Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    rw [hardSphereSeparatedPairFlatRegion]
    refine ⟨?_, ?_⟩
    · have hprod : p ∈ ball (0 : HSPosition 3) 1 ×ˢ
          ball (0 : HSPosition 3) 1 := ⟨hp.1, hp.2.1⟩
      change p ∈ hardSpherePairCoordinateEquiv ⁻¹'
        hardSphereFlatProductBallRegion 2
      rw [hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion]
      exact hprod
    · exact hp.2.2
  · intro x hx
    let p := hardSpherePairCoordinateEquiv.symm x
    have hpx : hardSpherePairCoordinateEquiv p = x := by
      simp [p]
    have hprod : p ∈ ball (0 : HSPosition 3) 1 ×ˢ
        ball (0 : HSPosition 3) 1 := by
      rw [← hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion]
      change hardSpherePairCoordinateEquiv p ∈ hardSphereFlatProductBallRegion 2
      rw [hpx]
      exact hx.1
    have hsep : 1 ≤ ‖p.1 - p.2‖ := by
      have hxsep := hx.2
      change 1 ≤ ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
            (fun a => x (0, a)) -
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
            (fun a => x (1, a))‖ at hxsep
      rw [← hpx, hardSpherePairCoordinate_block_zero,
        hardSpherePairCoordinate_block_one] at hxsep
      exact hxsep
    refine ⟨p, ⟨hprod.1, hprod.2, hsep⟩, hpx⟩
end HsVirial
