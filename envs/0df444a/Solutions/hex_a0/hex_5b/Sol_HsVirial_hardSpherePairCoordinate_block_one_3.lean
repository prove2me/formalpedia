-- Prove2me | solution 3 for HsVirial.hardSpherePairCoordinate_block_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:27.237375+00:00
-- url     : https://prove2.me/submissions/f93dd5e2-9ad0-4d62-9dc7-4f68a4781113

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
theorem solution (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (1, a)) = p.2 := by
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
  | (try unfold MeasurableEquiv.toLp; first | rfl | simp_all | ring | omega | grind | aesop)
