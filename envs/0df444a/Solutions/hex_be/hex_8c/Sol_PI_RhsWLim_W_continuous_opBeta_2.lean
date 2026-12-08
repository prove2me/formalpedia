-- Prove2me | solution 2 for PI.RhsWLim.W.continuous_opBeta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:59.487892+00:00
-- url     : https://prove2.me/submissions/f2660bd8-6497-488a-9d8b-38ae9b118289

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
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
theorem solution (k : ℕ) (a : Fin k) : Continuous (fun q : TrE k => opBeta k q a) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold TrE; try unfold opBeta; first | fun_prop | continuity | measurability | simp_all | aesop)
