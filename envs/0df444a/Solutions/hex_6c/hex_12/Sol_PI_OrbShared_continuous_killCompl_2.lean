-- Prove2me | solution 2 for PI.OrbShared.continuous_killCompl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:11.564813+00:00
-- url     : https://prove2.me/submissions/0c338944-054d-4baf-864b-b4b55c0bb591

import Mathlib
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OrbShared
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {σ τ υ R : Type*} [CommRing R]
theorem solution [UniformSpace R] [DiscreteUniformity R] (e : υ ↪ τ) :
    Continuous (killCompl (R := R) e : MvPowerSeries τ R → MvPowerSeries υ R) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MvPowerSeries; first | fun_prop | continuity | measurability | simp_all | aesop)
