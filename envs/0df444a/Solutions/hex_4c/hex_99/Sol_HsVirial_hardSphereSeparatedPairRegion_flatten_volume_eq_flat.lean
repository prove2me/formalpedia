-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_flatten_volume_eq_flat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:10.607625+00:00
-- url     : https://prove2.me/submissions/96b86dae-3e7f-4846-b011-947d3e668071

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_9f.hex_f0.Thm_HsVirial_hardSpherePairCoordinateEquiv_image_separatedPairRegion

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        (hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion) =
      (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        hardSphereSeparatedPairFlatRegion := by
  rw [hardSpherePairCoordinateEquiv_image_separatedPairRegion]
end HsVirial
