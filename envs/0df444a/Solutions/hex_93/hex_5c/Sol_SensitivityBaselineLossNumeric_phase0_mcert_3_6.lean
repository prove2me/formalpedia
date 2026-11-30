-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_3_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:43:12.941752+00:00
-- url     : https://prove2.me/submissions/143ca1d0-1b4b-4329-8e6c-f8c4c3c35654

import Definitions.hex_93.hex_d0.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_06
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


theorem _root_.solution : Certified phase0 input0 output0 3 6 phase0_mdual_3_6  := by
  decide +kernel


