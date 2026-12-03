-- Prove2me | solution 1 for GlobalTheory.T.exists_unitCharacter_of_galoisStable_line_cLTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:32:11.17735+00:00
-- url     : https://prove2.me/submissions/cdef6c42-b19c-421b-a85f-e6adaa94fe32

import Mathlib
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCharacterOfGaloisStableLineCLTate
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_73.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCharacterOfGaloisStableLineCLTateStatement
import Theorems.hex_04.hex_34.Thm_GlobalTheory_Per_exists_unit_character_of_stable_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (y : ℂ_[l]), y ≠ 0 → (∀ g : GQ l, ∃ x : ℚ_[l], Per.σC g y = algebraMap ℚ_[l] ℂ_[l] x * y) → ∃ η : GQ l →* ℤ_[l]ˣ, ∀ g : GQ l, Per.σC g y = algebraMap ℚ_[l] ℂ_[l] ((η g : ℤ_[l]) : ℚ_[l]) * y := by
  first | exact @GlobalTheory.Per.exists_unit_character_of_stable_line | exact GlobalTheory.Per.exists_unit_character_of_stable_line | (intros; apply GlobalTheory.Per.exists_unit_character_of_stable_line <;> assumption)
end _root_.GlobalTheory.T
