-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.HLsc.measurableSet_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:24:33.499105+00:00
-- url     : https://prove2.me/submissions/3ff32cba-ea70-4512-a8c1-a2c5284dd0ce

import Mathlib
import Definitions.hex_ff.hex_e7.Def_Formalism_HermitianCurvature_StatementE
import Definitions.hex_8f.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Herglotz
import Definitions.hex_33.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerglotzLowerSemicontinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HLsc
open Real Filter Topology Finset MeasureTheory Formalism.FourierDecayAlt.P.Herglotz
variable {d : ℕ}
theorem solution : MeasurableSet (cube d) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cube; first | fun_prop | continuity | measurability | simp_all | aesop)
