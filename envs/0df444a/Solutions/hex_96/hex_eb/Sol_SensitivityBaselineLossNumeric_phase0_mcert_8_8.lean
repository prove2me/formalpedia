-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_8_8
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:59:27.440708+00:00
-- url     : https://prove2.me/submissions/b4cf1263-56da-4b2c-bb04-714c8a7acbfa

import Definitions.hex_2a.hex_17.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M08_08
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


theorem _root_.solution : Certified phase0 input0 output0 8 8 phase0_mdual_8_8  := by
  decide +kernel


