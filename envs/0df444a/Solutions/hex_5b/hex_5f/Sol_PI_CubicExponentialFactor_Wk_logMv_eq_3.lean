-- Prove2me | solution 3 for PI.CubicExponentialFactor.Wk.logMv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:08.97532+00:00
-- url     : https://prove2.me/submissions/b48a1946-fb94-44c7-b2b2-1ecbabccb107

import Definitions.hex_1e.hex_17.Def_Formalism_PeriodIntegrals_CubicExponentialFactor
import Definitions.hex_46.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_CoeffSingleLg
import Definitions.hex_7c.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubicExponentialFactor_NormAddLeOne
import Definitions.hex_d2.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubicExponentialFactor_ExpMvAddC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CubicExponentialFactor PI.CubicExponentialFactor.Wk
open PI.CubicExponentialFactor MvPowerSeries PI.FglShared
set_option linter.unusedSimpArgs false
variable {p : ℕ} [Fact p.Prime]
theorem solution {σ : Type} (F : MvPowerSeries σ ℂ_[p]) : logMv F = logS F := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold logMv; try unfold logS; first | rfl | ring | abel | norm_num | simp_all | grind)
