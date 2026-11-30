-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_7_9
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:59:01.916878+00:00
-- url     : https://prove2.me/submissions/ce2d7e88-3925-4f2a-a5b5-88d68905f20a

import Definitions.hex_74.hex_9b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_09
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


theorem _root_.solution : Certified phase0 input0 output0 7 9 phase0_mdual_7_9  := by
  decide +kernel


