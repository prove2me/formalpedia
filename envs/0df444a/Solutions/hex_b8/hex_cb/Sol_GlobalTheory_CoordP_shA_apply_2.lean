-- Prove2me | solution 2 for GlobalTheory.CoordP.shA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:11.12433+00:00
-- url     : https://prove2.me/submissions/ebf9cf11-ae2b-4557-9147-e0be6edb9246

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_da.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIdealMulSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CoordP
variable {p : ℕ} [Fact p.Prime]
theorem solution (G : HTGroup p) (x : G.C) : shA G x = sh G x := by 
  rfl
