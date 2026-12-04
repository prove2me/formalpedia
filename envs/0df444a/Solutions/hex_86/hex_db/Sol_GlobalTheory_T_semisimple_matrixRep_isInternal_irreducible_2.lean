-- Prove2me | solution 2 for GlobalTheory.T.semisimple_matrixRep_isInternal_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:54:05.283227+00:00
-- url     : https://prove2.me/submissions/ff3d6ef0-a6d0-406b-ac12-a08c1699f430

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
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) k), IsSSRep ρ → ∃ (n : ℕ) (Vs : Fin n → Submodule k (Fin a → k)), DirectSum.IsInternal Vs ∧ ∀ j, IsIrrSub ρ (Vs j) := by
  first
  | exact (fun k Γ Field k Group Γ a ρ => (fun hh1 => ((GlobalTheory.semisimple_matrix_rep_decomp k _ _ k _ _ a ρ) hh1)))
  | (intros; exact (fun k Γ Field k Group Γ a ρ => (fun hh1 => ((GlobalTheory.semisimple_matrix_rep_decomp k _ _ k _ _ a ρ) hh1))))
  | (apply GlobalTheory.semisimple_matrix_rep_decomp <;> first | assumption | infer_instance)
