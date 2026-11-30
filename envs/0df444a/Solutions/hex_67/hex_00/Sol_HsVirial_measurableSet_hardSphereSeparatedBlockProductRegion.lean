-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereSeparatedBlockProductRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:50.591768+00:00
-- url     : https://prove2.me/submissions/1f9fc91a-71b0-485b-8698-cea1c8aa7572

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_6a.hex_2c.Thm_HsVirial_measurableSet_hardSphereSeparatedPairProductRegion
import Theorems.hex_2f.hex_67.Thm_HsVirial_measurableSet_hardSphereProductBallRegion


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (m q : Nat) :
    MeasurableSet (hardSphereSeparatedBlockProductRegion m q) := by
  exact (measurableSet_hardSphereSeparatedPairProductRegion m).prod
    (measurableSet_hardSphereProductBallRegion q)
end HsVirial
