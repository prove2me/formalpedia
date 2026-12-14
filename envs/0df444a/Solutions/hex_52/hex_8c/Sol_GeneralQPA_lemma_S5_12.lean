-- Prove2me | solution 1 for GeneralQPA.lemma_S5_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:02:33.463558+00:00
-- url     : https://prove2.me/submissions/a76efd88-f5fb-485e-9a73-66fed180d127

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.12 (Relative difference inequalities), PDF 60. For `0 < A < B` and `a, b ∈ ℝ`:
`a/A ≤ b/B ⇔ a/A ≤ (b − a)/(B − A) ⇔ b/B ≤ (b − a)/(B − A)`, and the same for the reversed
inequalities (Eq. (S296)). -/
theorem solution (A B a b : ℝ) (hA : 0 < A) (hAB : A < B) :
    ((a / A ≤ b / B ↔ a / A ≤ (b - a) / (B - A)) ∧
      (a / A ≤ (b - a) / (B - A) ↔ b / B ≤ (b - a) / (B - A))) ∧
    ((b / B ≤ a / A ↔ (b - a) / (B - A) ≤ a / A) ∧
      ((b - a) / (B - A) ≤ a / A ↔ (b - a) / (B - A) ≤ b / B)) := by
  have hB : 0 < B := lt_trans hA hAB
  have hBA : 0 < B - A := sub_pos.mpr hAB
  rw [div_le_div_iff₀ hA hB, div_le_div_iff₀ hA hBA, div_le_div_iff₀ hB hBA, div_le_div_iff₀ hB hA,
    div_le_div_iff₀ hBA hA, div_le_div_iff₀ hBA hB]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩,
    ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩ <;> nlinarith
