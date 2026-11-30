-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.sStable_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:28:35.338326+00:00
-- url     : https://prove2.me/submissions/2b861021-012f-4567-9078-3e3d8b80cf57

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Theorems.hex_88.hex_b5.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_one
import Theorems.hex_78.hex_18.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_mul
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero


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
theorem _root_.solution {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} (hI : SStable I) (n : ℕ) :
    SStable (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact sStable_one
  | succ n ih => rw [pow_succ]; exact sStable_mul ih hI
end PI.UnitaryGroupMassFormula.CntFormula.R6
