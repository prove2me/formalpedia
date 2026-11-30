-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.phase0_mcert_4_8
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:54:18.215567+00:00
-- url     : https://prove2.me/submissions/ca52832b-1eff-4e82-8306-52f28206e512

import Definitions.hex_3e.hex_bb.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M04_08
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


theorem _root_.solution : Certified phase0 input0 output0 4 8 phase0_mdual_4_8  := by
  decide +kernel


