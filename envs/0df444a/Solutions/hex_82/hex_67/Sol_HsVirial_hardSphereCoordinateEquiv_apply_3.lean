-- Prove2me | solution 3 for HsVirial.hardSphereCoordinateEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:23.749372+00:00
-- url     : https://prove2.me/submissions/449e1478-0f2e-418a-92f4-1ca2599195a3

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
