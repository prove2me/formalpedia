-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_7_7
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:57:53.821509+00:00
-- url     : https://prove2.me/submissions/3cfd7197-e7c3-48ec-86dd-362559a051dc

import Definitions.hex_0c.hex_44.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_07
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


theorem _root_.solution : Certified phase0 input0 output0 7 7 phase0_mdual_7_7  := by
  decide +kernel


