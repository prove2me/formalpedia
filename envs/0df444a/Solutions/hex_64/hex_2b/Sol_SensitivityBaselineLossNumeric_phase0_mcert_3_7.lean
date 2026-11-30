-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_3_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:43:22.995329+00:00
-- url     : https://prove2.me/submissions/1ec69c77-37e8-4d58-bd07-9ec2484d0f83

import Definitions.hex_a2.hex_1f.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_07
import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false


theorem _root_.solution : Certified phase0 input0 output0 3 7 phase0_mdual_3_7  := by
  decide +kernel


