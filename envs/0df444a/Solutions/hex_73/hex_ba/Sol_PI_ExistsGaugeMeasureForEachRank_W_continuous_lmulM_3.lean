-- Prove2me | solution 3 for PI.ExistsGaugeMeasureForEachRank.W.continuous_lmulM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:23:24.522015+00:00
-- url     : https://prove2.me/submissions/b70d294c-66ec-4d47-9f8c-b13e049ebcaa

import Mathlib
import Definitions.hex_97.hex_76.Def_Formalism_PeriodIntegrals_ExistsGaugeMeasureForEachRank
import Definitions.hex_21.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_DglApplyOff
import Definitions.hex_11.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_OfRealCoordsSmulCenterCoord
import Definitions.hex_dc.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_ContinuousLmulM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology Set Real
open scoped ENNReal
open PI PI.ExistsGaugeMeasureForEachRank PI.ExistsGaugeMeasureForEachRank.W
variable {r : ℕ}
theorem solution (a : Mat 0 r) : Continuous (lmulM (k := 0) (r := r) a) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
