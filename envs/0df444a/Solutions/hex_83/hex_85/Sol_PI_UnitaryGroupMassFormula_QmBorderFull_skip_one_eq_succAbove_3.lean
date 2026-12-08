-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.QmBorderFull.skip_one_eq_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:50.166164+00:00
-- url     : https://prove2.me/submissions/7eecdc63-982d-4941-8a50-26eaaf14ee0c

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold skip1; try unfold p.succAbove; first | rfl | omega | ring | norm_num | simp_all | grind)
