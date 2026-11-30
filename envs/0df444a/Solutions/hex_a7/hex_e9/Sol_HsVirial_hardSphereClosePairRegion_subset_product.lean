-- Prove2me | solution 1 for HsVirial.hardSphereClosePairRegion_subset_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:36.804134+00:00
-- url     : https://prove2.me/submissions/ecdb528f-88e6-4f9b-8f0c-86f127a59910

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    hardSphereClosePairRegion ⊆
      ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1 := by
  intro p hp
  exact ⟨hp.1, hp.2.1⟩
end HsVirial
