-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UnimodLocStd.target_of_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:10:52.321602+00:00
-- url     : https://prove2.me/submissions/ae56e42b-5977-4768-9fa0-53d0ab0feb2e

import Definitions.hex_32.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_StdHSingleZero
import Definitions.hex_47.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_Imports
import Definitions.hex_5d.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_ExistsIsometryMemLocalizedAtSingle
import Theorems.hex_e2.hex_e8.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_stepB_of_key
import Theorems.hex_7d.hex_4b.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_stepC
import Theorems.hex_c0.hex_85.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_target_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable {a : ℕ} {b c : ℤ} {d : ℕ} {ha : 0 < a} {hd : 0 < d} {lam : ℂ} {hlam : lam ≠ 0}
namespace PI.UnitaryGroupMassFormula.UnimodLocStd
theorem _root_.solution (hkey : KeyRep) : PI.UnimodLocStd := target_of (stepB_of_key hkey) stepC
end PI.UnitaryGroupMassFormula.UnimodLocStd
