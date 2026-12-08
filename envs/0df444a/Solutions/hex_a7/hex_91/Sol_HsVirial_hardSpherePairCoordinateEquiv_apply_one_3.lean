-- Prove2me | solution 3 for HsVirial.hardSpherePairCoordinateEquiv_apply_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:37.10291+00:00
-- url     : https://prove2.me/submissions/85f28383-d769-4205-9159-3454a92d073a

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
theorem solution
    (p : HSPosition 3 × HSPosition 3) (a : Fin 3) :
    hardSpherePairCoordinateEquiv p (1, a) = p.2.ofLp a := by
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
  | (try unfold ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
