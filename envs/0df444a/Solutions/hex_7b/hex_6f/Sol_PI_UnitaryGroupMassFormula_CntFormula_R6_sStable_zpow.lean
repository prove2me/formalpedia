-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.sStable_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:57.173446+00:00
-- url     : https://prove2.me/submissions/24a65f26-caf2-4a51-a875-067e99c633cd

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Theorems.hex_96.hex_e4.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_pow
import Theorems.hex_bb.hex_2d.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : SStable I) (n : ℤ) :
    SStable (I ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_coe, zpow_natCast]; exact sStable_pow hI n
  | negSucc n => rw [zpow_negSucc]; exact sStable_inv (sStable_pow hI _)
end PI.UnitaryGroupMassFormula.CntFormula.R6
