-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSpherePairCoordinateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:39.67328+00:00
-- url     : https://prove2.me/submissions/beb9830f-6381-4404-959d-f7f7eeb097bf

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_05.hex_15.Thm_HsVirial_measurePreserving_hardSphereCoordinateEquiv

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    MeasurePreserving hardSpherePairCoordinateEquiv := by
  change MeasurePreserving
    ((MeasurableEquiv.finTwoArrow (α := HSPosition 3)).symm.trans
      (hardSphereCoordinateEquiv 3)) volume volume
  exact (MeasurePreserving.symm
      (MeasurableEquiv.finTwoArrow (α := HSPosition 3))
      (volume_preserving_finTwoArrow (HSPosition 3))).trans
    (measurePreserving_hardSphereCoordinateEquiv 3)
end HsVirial
