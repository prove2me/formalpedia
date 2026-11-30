-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_1_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:37:58.69901+00:00
-- url     : https://prove2.me/submissions/54368c0c-f8e3-4b47-ad21-8a4d8f210917

import Definitions.hex_b3.hex_4e.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M01_07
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


theorem _root_.solution : Certified phase0 input0 output0 1 7 phase0_mdual_1_7  := by
  decide +kernel


