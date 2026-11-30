-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.up_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:31:44.044463+00:00
-- url     : https://prove2.me/submissions/89af7e46-db17-4b64-a809-740811f0c6a6

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Theorems.hex_5f.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_lo_det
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
theorem _root_.solution {A : Matrix (Fin k) (Fin k) K} (hA : IsUpUni A) : A.det = 1 := by
  rw [← Matrix.det_transpose]; exact lo_det (up_iff_lo_transpose.mp hA)
end PI.TermsAtPtFiniteW.CellW
