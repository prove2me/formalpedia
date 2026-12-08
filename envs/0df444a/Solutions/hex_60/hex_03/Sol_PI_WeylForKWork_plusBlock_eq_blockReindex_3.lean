-- Prove2me | solution 3 for PI.WeylForKWork.plusBlock_eq_blockReindex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:41.767822+00:00
-- url     : https://prove2.me/submissions/05d307c7-65a0-4abb-b0db-4520c9fc6fe6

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
  | (try unfold iPl; try unfold blR; try unfold fromBlocks; first | rfl | omega | ring | norm_num | simp_all | grind)
