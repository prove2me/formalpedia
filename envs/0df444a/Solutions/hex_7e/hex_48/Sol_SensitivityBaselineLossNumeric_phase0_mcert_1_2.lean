-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_1_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:32:43.370566+00:00
-- url     : https://prove2.me/submissions/40536700-3d79-4a16-ad8b-075c2766aec6

import Definitions.hex_fa.hex_48.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M01_02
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


theorem _root_.solution : Certified phase0 input0 output0 1 2 phase0_mdual_1_2  := by
  decide +kernel


