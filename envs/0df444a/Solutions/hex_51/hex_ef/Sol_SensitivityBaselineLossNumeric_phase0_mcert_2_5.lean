-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_2_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:40:20.519128+00:00
-- url     : https://prove2.me/submissions/a6a3135c-6cb5-4899-b6a2-2c6b7497321d

import Definitions.hex_88.hex_c3.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M02_05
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


theorem _root_.solution : Certified phase0 input0 output0 2 5 phase0_mdual_2_5  := by
  decide +kernel


