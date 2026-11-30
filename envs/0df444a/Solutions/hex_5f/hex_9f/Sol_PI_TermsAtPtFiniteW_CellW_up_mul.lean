-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.up_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:09:24.153058+00:00
-- url     : https://prove2.me/submissions/ebdb909a-741d-45ce-9d32-bd293cbf715a

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Theorems.hex_fd.hex_d4.Thm_PI_TermsAtPtFiniteW_CellW_lo_mul
import Theorems.hex_b1.hex_ce.Thm_PI_TermsAtPtFiniteW_CellW_up_iff_lo_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} [Field K] {k : ℕ}
namespace PI.TermsAtPtFiniteW.CellW
theorem _root_.solution {A B : Matrix (Fin k) (Fin k) K} (hA : IsUpUni A) (hB : IsUpUni B) : IsUpUni (A * B) := by
  rw [up_iff_lo_transpose] at *
  rw [Matrix.transpose_mul]; exact lo_mul hB hA
end PI.TermsAtPtFiniteW.CellW
