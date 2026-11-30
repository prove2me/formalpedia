-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_3_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:41:54.207302+00:00
-- url     : https://prove2.me/submissions/0ea62a49-e244-4791-96e4-e27aae72414f

import Definitions.hex_a0.hex_0a.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_03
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


theorem _root_.solution : Certified phase0 input0 output0 3 3 phase0_mdual_3_3  := by
  decide +kernel


