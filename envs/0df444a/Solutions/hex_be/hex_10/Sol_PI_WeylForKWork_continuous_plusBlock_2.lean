-- Prove2me | solution 2 for PI.WeylForKWork.continuous_plusBlock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:24.033462+00:00
-- url     : https://prove2.me/submissions/96e9e13b-a797-4020-81a8-b004ecc4fc68

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_c3.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix
variable {N : ℕ}
theorem solution (ε : Fin N → Bool) : Continuous (iPl ε) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold iPl; first | fun_prop | continuity | measurability | simp_all | aesop)
