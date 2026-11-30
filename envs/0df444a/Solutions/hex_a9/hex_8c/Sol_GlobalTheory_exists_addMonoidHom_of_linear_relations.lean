-- Prove2me | solution 1 for GlobalTheory.exists_addMonoidHom_of_linear_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:25.096646+00:00
-- url     : https://prove2.me/submissions/2ac8d163-f3f4-4c18-9fd0-6c34b7b88347

import Mathlib
import Definitions.hex_c3.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsExtra
import Definitions.hex_bd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddMonoidHomOfLinearRelations
import Theorems.hex_82.hex_e5.Thm_GlobalTheory_NormBoundTheorem_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (M ι T : Type) [AddCommGroup T] [Module ℚ T] (Y : ι → M → ℚ) (t : ι → T), (∀ (s : Finset ι) (c : ι → ℚ), ∑ i ∈ s, c i • Y i = 0 → ∑ i ∈ s, c i • t i = 0) → ∃ Ξ : (M → ℚ) →+ T, ∀ i, Ξ (Y i) = t i := by
  first
  | exact @_root_.GlobalTheory.NormBoundTheorem.main
  | exact _root_.GlobalTheory.NormBoundTheorem.main
  | (apply _root_.GlobalTheory.NormBoundTheorem.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.NormBoundTheorem.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NormBoundTheorem.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NormBoundTheorem.main ..)
end GlobalTheory
