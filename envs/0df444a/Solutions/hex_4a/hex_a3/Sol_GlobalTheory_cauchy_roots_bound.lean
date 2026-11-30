-- Prove2me | solution 1 for GlobalTheory.cauchy_roots_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:37:52.499248+00:00
-- url     : https://prove2.me/submissions/f13f2830-5d04-424d-845e-e7e5336ff7a1

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm
import Definitions.hex_83.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeCardMulBoundOfEsymmNormLe
import Theorems.hex_d3.hex_02.Thm_GlobalTheory_ElementarySymmetricNormBound_norm_unit_le_of_esymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (B : Multiset ℂˣ) (M : ℝ), B.card = n → 1 ≤ M →
    (∀ j, 1 ≤ j → j ≤ n → ‖(B.map fun b : ℂˣ => (b : ℂ)).esymm j‖ ≤ M) →
    ∀ b ∈ B, ‖(b : ℂ)‖ ≤ n * M := by
  first
  | exact @_root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm
  | exact _root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm
  | (apply _root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm <;> assumption)
  | (intros; apply _root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm ..)
end GlobalTheory
