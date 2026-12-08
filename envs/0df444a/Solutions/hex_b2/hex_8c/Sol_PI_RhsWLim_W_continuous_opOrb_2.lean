-- Prove2me | solution 2 for PI.RhsWLim.W.continuous_opOrb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:42.198847+00:00
-- url     : https://prove2.me/submissions/496e35f5-50c5-4d80-a29d-ffe5f46b1eb7

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
variable {k r : ℕ}
theorem solution (T' : ℝ) : Continuous (opOrb k r T') := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold opOrb; first | fun_prop | continuity | measurability | simp_all | aesop)
