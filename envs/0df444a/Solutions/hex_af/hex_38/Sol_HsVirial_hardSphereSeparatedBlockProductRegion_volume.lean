-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedBlockProductRegion_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:00.6087+00:00
-- url     : https://prove2.me/submissions/31d7b007-bae2-41d2-a994-a9b182375f3d

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_d7.hex_08.Thm_HsVirial_hardSphereSeparatedPairProductRegion_volume
import Theorems.hex_40.hex_23.Thm_HsVirial_hardSphereProductBallRegion_volume


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (m q : Nat) :
    (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
      (Fin q → HSPosition 3))).real
        (hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by
  change (volume (hardSphereSeparatedBlockProductRegion m q)).toReal = _
  rw [hardSphereSeparatedBlockProductRegion, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul]
  change (volume : Measure (Fin m → (HSPosition 3 × HSPosition 3))).real
      (hardSphereSeparatedPairProductRegion m) *
      (volume : Measure (Fin q → HSPosition 3)).real
        (hardSphereProductBallRegion q) = _
  rw [hardSphereSeparatedPairProductRegion_volume,
    hardSphereProductBallRegion_volume]
end HsVirial
