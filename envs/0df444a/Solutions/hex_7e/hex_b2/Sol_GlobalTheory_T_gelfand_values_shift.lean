-- Prove2me | solution 1 for GlobalTheory.T.gelfand_values_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:36.105223+00:00
-- url     : https://prove2.me/submissions/b160dae0-1b64-4597-964f-f1252ee2ea2b

import Mathlib
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_GelfValSym_gelfVal_shift_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (χ : Fin n → ℂ), (∀ (t : ℂ) (k : ℕ), gelfVal (fun a => χ a + t) k = ∑ j ∈ range (k + 1), (k.choose j : ℂ) * t ^ (k - j) * gelfVal χ j) ∧ gelfVal χ 0 = n ∧ ∀ (s : Equiv.Perm (Fin n)) (k : ℕ), gelfVal (χ ∘ s) k = gelfVal χ k := by
  first | exact @GlobalTheory.GelfValSym.gelfVal_shift_symm | exact GlobalTheory.GelfValSym.gelfVal_shift_symm | (intros; apply GlobalTheory.GelfValSym.gelfVal_shift_symm <;> assumption)
end _root_.GlobalTheory.T
