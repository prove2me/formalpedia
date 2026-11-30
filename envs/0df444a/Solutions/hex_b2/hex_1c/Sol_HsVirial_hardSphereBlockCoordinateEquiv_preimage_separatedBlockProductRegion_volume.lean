-- Prove2me | solution 1 for HsVirial.hardSphereBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:14.257138+00:00
-- url     : https://prove2.me/submissions/07f55f73-5c3e-4801-9d11-1bf215946658

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_67.hex_00.Thm_HsVirial_measurableSet_hardSphereSeparatedBlockProductRegion
import Theorems.hex_af.hex_38.Thm_HsVirial_hardSphereSeparatedBlockProductRegion_volume
import Theorems.hex_6c.hex_2a.Thm_HsVirial_measurePreserving_hardSphereBlockCoordinateEquiv

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    (m q : Nat) :
    (volume : Measure (Fin (m * 2 + q) → HSPosition 3)).real
        ((hardSphereBlockCoordinateEquiv m q) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by
  let hmap := measurePreserving_hardSphereBlockCoordinateEquiv m q
  calc
    (volume : Measure (Fin (m * 2 + q) → HSPosition 3)).real
        ((hardSphereBlockCoordinateEquiv m q) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      (Measure.map (hardSphereBlockCoordinateEquiv m q)
        (volume : Measure (Fin (m * 2 + q) → HSPosition 3))).real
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
