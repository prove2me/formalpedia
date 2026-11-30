-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_eq_product_sdiff_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:32.202721+00:00
-- url     : https://prove2.me/submissions/39ed78e1-2136-4402-8446-1c5cdfdb3fd1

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
    hardSphereSeparatedPairRegion =
      (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) \
        hardSphereClosePairRegion := by
  ext p
  simp only [hardSphereSeparatedPairRegion, hardSphereClosePairRegion,
    mem_sdiff, mem_prod, mem_ball, dist_zero_right, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp1, hp2, hsep⟩
    refine ⟨⟨hp1, hp2⟩, ?_⟩
    intro hclose
    exact (not_lt_of_ge hsep) hclose.2.2
  · rintro ⟨⟨hp1, hp2⟩, hnotclose⟩
    refine ⟨hp1, hp2, le_of_not_gt ?_⟩
    intro hclose
    exact hnotclose ⟨hp1, hp2, hclose⟩
end HsVirial
