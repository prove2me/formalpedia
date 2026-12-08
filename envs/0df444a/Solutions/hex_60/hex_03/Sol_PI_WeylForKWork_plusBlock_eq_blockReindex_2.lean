-- Prove2me | solution 2 for PI.WeylForKWork.plusBlock_eq_blockReindex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:47:23.487451+00:00
-- url     : https://prove2.me/submissions/0869861e-d61a-4873-914a-3ef9e9e57094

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
theorem solution (ε : Fin N → Bool) (h : Matrix (Fin (nPl ε)) (Fin (nPl ε)) ℂ) :
    iPl ε h = blR ε (fromBlocks h 0 0 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
