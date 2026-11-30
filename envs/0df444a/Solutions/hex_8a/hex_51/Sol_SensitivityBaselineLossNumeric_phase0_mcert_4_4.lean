-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_4_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:50:19.766128+00:00
-- url     : https://prove2.me/submissions/fecb8953-b305-49f6-8d11-fb1d8eb9c584

import Definitions.hex_36.hex_3b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_04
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


theorem _root_.solution : Certified phase0 input0 output0 4 4 phase0_mdual_4_4  := by
  decide +kernel


