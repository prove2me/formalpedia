-- Prove2me | solution 2 for HsVirial.hardSphereCoordinateEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:11.739918+00:00
-- url     : https://prove2.me/submissions/c76b38b4-f088-4297-8583-c8a641b284ee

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
theorem solution {k : Nat}
    [NeZero k] (r : HardSphereConfiguration k 3)
    (i : Fin (k - 1)) (a : Fin 3) :
    hardSphereCoordinateEquiv k r (i, a) = r i a := by 
  rfl
