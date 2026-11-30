-- Prove2me | solution 1 for HsVirial.hardSphereReindexedBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:16.409235+00:00
-- url     : https://prove2.me/submissions/39a786ca-3b0d-4dc2-9667-31a765f67278

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_67.hex_00.Thm_HsVirial_measurableSet_hardSphereSeparatedBlockProductRegion
import Theorems.hex_af.hex_38.Thm_HsVirial_hardSphereSeparatedBlockProductRegion_volume
import Theorems.hex_02.hex_e8.Thm_HsVirial_measurePreserving_hardSphereReindexedBlockCoordinateEquiv

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n) :
    (volume : Measure (Fin n → HSPosition 3)).real
        ((hardSphereReindexedBlockCoordinateEquiv e) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by
  let hmap := measurePreserving_hardSphereReindexedBlockCoordinateEquiv e
  calc
    (volume : Measure (Fin n → HSPosition 3)).real
        ((hardSphereReindexedBlockCoordinateEquiv e) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      (Measure.map (hardSphereReindexedBlockCoordinateEquiv e)
        (volume : Measure (Fin n → HSPosition 3))).real
        (hardSphereSeparatedBlockProductRegion m q) := by
      exact congrArg ENNReal.toReal
        (Measure.map_apply hmap.measurable
          (measurableSet_hardSphereSeparatedBlockProductRegion m q)).symm
    _ = (volume : Measure
          ((Fin m → (HSPosition 3 × HSPosition 3)) ×
            (Fin q → HSPosition 3))).real
        (hardSphereSeparatedBlockProductRegion m q) := by
      rw [hmap.map_eq]
    _ = ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q :=
      hardSphereSeparatedBlockProductRegion_volume m q
end HsVirial
