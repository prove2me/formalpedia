-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.up_iff_lo_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:00:16.585073+00:00
-- url     : https://prove2.me/submissions/c28fe24b-4cc4-4e98-b673-6eaaba0bda60

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase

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
theorem _root_.solution {U : Matrix (Fin k) (Fin k) K} : IsUpUni U ↔ IsLoUni U.transpose := by
  constructor
  · intro h i j
    exact ⟨fun hij => (h j i).1 hij, fun hij => (h j i).2 hij.symm⟩
  · intro h i j
    exact ⟨fun hij => (h j i).1 hij, fun hij => (h j i).2 hij.symm⟩
end PI.TermsAtPtFiniteW.CellW
