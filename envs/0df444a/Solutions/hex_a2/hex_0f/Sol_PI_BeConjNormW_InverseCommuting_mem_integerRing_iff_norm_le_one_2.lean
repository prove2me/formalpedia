-- Prove2me | solution 2 for PI.BeConjNormW.InverseCommuting.mem_integerRing_iff_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:18.024408+00:00
-- url     : https://prove2.me/submissions/bb0b0d78-9325-426f-9b63-883ca53683e9

import Mathlib
import Definitions.hex_39.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_Development
import Definitions.hex_12.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_MemIntegerRingIffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open PI PI.BeConjNormW
open PI.BeConjNormW.InverseCommuting
variable {p : ℕ} [Fact p.Prime]
theorem solution (x : ℂ_[p]) : x ∈ PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients.intRing p ↔ ‖x‖ ≤ 1 := by 
  exact Iff.rfl
