-- Prove2me | solution 1 for GlobalTheory.T.proper_map_bump_function_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:02.464134+00:00
-- url     : https://prove2.me/submissions/7657e5a3-3d24-4f75-b5b2-7d1c52c37d6c

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExists
import Mathlib
import Definitions.hex_64.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExistsStatement
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_exists_schwartz_bump_of_proper_onto_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {P U : Type} [TopologicalSpace P] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (π : P → U), Continuous π → ∀ (W' : Set U), IsOpen W' →
    (∀ S : Set U, IsCompact S → S ⊆ W' → IsCompact (π ⁻¹' S)) → ∀ (p₀ : P), π p₀ ∈ W' →
    ∀ (O : Set P), IsOpen O → π ⁻¹' {π p₀} ⊆ O →
    ∃ (φ : SchwartzMap U ℂ) (C : Set P), (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) ∧ 0 < (φ (π p₀)).re ∧ IsCompact C ∧ C ⊆ O ∧
      ∀ p ∉ C, φ (π p) = 0 := by
  first | exact @GlobalTheory.exists_schwartz_bump_of_proper_onto_open | exact GlobalTheory.exists_schwartz_bump_of_proper_onto_open | (intros; apply GlobalTheory.exists_schwartz_bump_of_proper_onto_open <;> assumption)
end _root_.GlobalTheory.T
