-- Prove2me | solution 2 for GlobalTheory.Hk.RealChar.measurable_kerW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:48.617567+00:00
-- url     : https://prove2.me/submissions/c9838bef-8060-4315-9fdd-44cc3625a0e6

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_d2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpSumBoundsStatement
import Definitions.hex_03.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRayClassFamilyFOneGeOfRealCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.RealChar
theorem solution (y : ℝ) : Measurable (kerW y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold kerW; first | fun_prop | continuity | measurability | simp_all | aesop)
