-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.QmBorderFull.skip_one_eq_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:33.165192+00:00
-- url     : https://prove2.me/submissions/2798cdb6-05ca-45b3-9568-a712f9b58947

import Definitions.hex_2c.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderMinorRotation_Development
import Definitions.hex_0d.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderMinorRotation_SkipOneEqSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderFull
open PI
theorem solution {t : ℕ} (p : Fin (t + 1)) (i : Fin t) : skip1 p i = p.succAbove i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
