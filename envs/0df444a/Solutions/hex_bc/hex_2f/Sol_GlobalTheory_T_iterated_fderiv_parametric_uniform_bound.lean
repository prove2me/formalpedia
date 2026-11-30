-- Prove2me | solution 1 for GlobalTheory.T.iterated_fderiv_parametric_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:49.065214+00:00
-- url     : https://prove2.me/submissions/8203dc54-7c7c-49be-9042-d4ea02099729

import Mathlib
import Definitions.hex_16.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBound
import Mathlib
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_exists_bound_iteratedFDeriv_snd_of_isCompact_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (ℝ × E)} {Φ : ℝ × E → F} {A : Set ℝ} {K : Set E}, IsOpen S → ContDiffOn ℝ ∞ Φ S → IsCompact A → IsCompact K → A ×ˢ K ⊆ S → ∀ k : ℕ, ∃ M : ℝ, ∀ ε ∈ A, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun y => Φ (ε, y)) x‖ ≤ M := by
  first | exact @GlobalTheory.exists_bound_iteratedFDeriv_snd_of_isCompact_prod | exact GlobalTheory.exists_bound_iteratedFDeriv_snd_of_isCompact_prod | (intros; apply GlobalTheory.exists_bound_iteratedFDeriv_snd_of_isCompact_prod <;> assumption)
end _root_.GlobalTheory.T
