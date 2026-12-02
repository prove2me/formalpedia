-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_ram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:40:17.902742+00:00
-- url     : https://prove2.me/submissions/88889702-28a0-43f2-8b96-998bb675b6e7

import Definitions.hex_ff.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKey
import Definitions.hex_aa.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepHSmulRight
import Definitions.hex_90.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKeyRam
import Theorems.hex_60.hex_64.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyStart_of_ram
import Theorems.hex_3f.hex_70.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyRep_of_start
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
theorem solution (hR : KeyStartRam) : KeyRep := by
  first
  | exact (PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_start (PI.UnitaryGroupMassFormula.UnimodLocStd.keyStart_of_ram hR))
  | (intros; exact (PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_start (PI.UnitaryGroupMassFormula.UnimodLocStd.keyStart_of_ram hR)))
  | (apply PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_start <;> first | assumption | infer_instance)
