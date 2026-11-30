-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_0_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:19:09.291279+00:00
-- url     : https://prove2.me/submissions/9baa7896-c6ee-4b31-a8a7-a5d984b89129

import Definitions.hex_a3.hex_49.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_03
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


theorem _root_.solution : Certified phase0 input0 output0 0 3 phase0_mdual_0_3  := by
  decide +kernel


