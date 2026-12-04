-- Prove2me | solution 1 for GlobalTheory.T.semisimple_matrixRep_isInternal_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:31:14.946209+00:00
-- url     : https://prove2.me/submissions/8aba653b-6a81-4786-929e-c269432358e6

import Mathlib
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_e8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducibleStatement
import Theorems.hex_ed.hex_69.Thm_GlobalTheory_semisimple_matrix_rep_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → ∃ (n : ℕ) (Vs : Fin n → Submodule k (Fin a → k)), DirectSum.IsInternal Vs ∧ ∀ j, IsIrrSub ρ (Vs j) := by
  first | exact @GlobalTheory.semisimple_matrix_rep_decomp | exact GlobalTheory.semisimple_matrix_rep_decomp | (intros; apply GlobalTheory.semisimple_matrix_rep_decomp <;> assumption)
end _root_.GlobalTheory.T
