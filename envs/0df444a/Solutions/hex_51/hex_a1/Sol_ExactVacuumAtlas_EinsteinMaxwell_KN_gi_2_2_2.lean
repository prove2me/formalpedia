-- Prove2me | solution 2 for ExactVacuumAtlas.EinsteinMaxwell.KN.gi_2_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:08.816948+00:00
-- url     : https://prove2.me/submissions/0ffaec31-b1ab-49f8-8fdf-8705d7131fb9

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
open Real
open ExactVacuumAtlas
open scoped ContDiff
open ExactVacuumAtlas.Kerr.In (Ui Wi)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.KN
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M a Q : ℝ)
theorem solution (x : Pt 4) : giKN M a Q 2 2 x = ((1:ℝ)) * Ui a (x 1) (x 2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
