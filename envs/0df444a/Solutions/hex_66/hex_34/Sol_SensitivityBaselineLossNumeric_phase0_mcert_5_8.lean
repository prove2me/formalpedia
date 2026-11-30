-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_5_8
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:56:43.324186+00:00
-- url     : https://prove2.me/submissions/8c0e55aa-1511-4431-98f7-def1640ae630

import Definitions.hex_7d.hex_d1.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_08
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


theorem _root_.solution : Certified phase0 input0 output0 5 8 phase0_mdual_5_8  := by
  decide +kernel


