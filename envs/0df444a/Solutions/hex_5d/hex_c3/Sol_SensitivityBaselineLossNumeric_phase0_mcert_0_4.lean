-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_0_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:20:19.267692+00:00
-- url     : https://prove2.me/submissions/161b5742-2eab-4d42-b0c2-a8973e750aa1

import Definitions.hex_c9.hex_33.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M00_04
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


theorem _root_.solution : Certified phase0 input0 output0 0 4 phase0_mdual_0_4  := by
  decide +kernel


