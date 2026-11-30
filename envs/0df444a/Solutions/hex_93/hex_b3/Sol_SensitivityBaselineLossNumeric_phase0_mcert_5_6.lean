-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_5_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:56:20.599623+00:00
-- url     : https://prove2.me/submissions/63159da1-f0f8-4be6-b2b4-97a8a4c65678

import Definitions.hex_a1.hex_be.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M05_06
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


theorem _root_.solution : Certified phase0 input0 output0 5 6 phase0_mdual_5_6  := by
  decide +kernel


