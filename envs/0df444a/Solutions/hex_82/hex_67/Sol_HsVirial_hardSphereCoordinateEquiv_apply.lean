-- Prove2me | solution 1 for HsVirial.hardSphereCoordinateEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:41.720133+00:00
-- url     : https://prove2.me/submissions/243fcf7d-e6ff-4d53-b9e8-c7b5629c4ed7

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
theorem _root_.solution {k : Nat}
    [NeZero k] (r : HardSphereConfiguration k 3)
    (i : Fin (k - 1)) (a : Fin 3) :
    hardSphereCoordinateEquiv k r (i, a) = r i a := by
  rfl
end HsVirial
