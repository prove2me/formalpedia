-- Prove2me | solution 1 for DefinableSaturated.definable_up_to_isomorphism_without_od_copy_consistent
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T05:15:55.430639+00:00
-- url     : https://prove2.me/submissions/6a0b4176-c166-4097-b4ed-78e967170e69

import Mathlib.ModelTheory.Satisfiability
import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Theorems.hex_8e.hex_9a.Thm_DefinableSaturated_consistent_with_ch

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

theorem solution :
    (Erdos501.FOL.ZFC ∪
      {Scotts.FOL.ScottStatement.scottSentence}).IsSatisfiable := by
  obtain ⟨M⟩ := DefinableSaturated.consistent_with_ch
  haveI : M ⊨ (Erdos501.FOL.ZFC ∪ {Scotts.FOL.ScottStatement.scottSentence}) := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro φ hφ
    rcases hφ with hZFC | rfl
    · exact M.is_model.realize_of_mem φ (Or.inl hZFC)
    · have hch := M.is_model.realize_of_mem Scotts.FOL.ScottStatement.scottCHSentence (Or.inr rfl)
      simp only [Scotts.FOL.ScottStatement.scottCHSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_inf] at hch
      exact hch.2
  exact ⟨FirstOrder.Language.Theory.ModelType.of _ M⟩
