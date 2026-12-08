-- Prove2me | solution 2 for GlobalTheory.ZetaHalfPlane.measurable_cutFract
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:05.323583+00:00
-- url     : https://prove2.me/submissions/dbf89e13-03fe-4b38-9566-890d54a5d9f7

import Mathlib
import Definitions.hex_25.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Set Filter Topology
open GlobalTheory GlobalTheory.ZetaHalfPlane
theorem solution : Measurable cutFract := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cutFract; first | fun_prop | continuity | measurability | simp_all | aesop)
