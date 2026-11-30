-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.balanced_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:47:07.818663+00:00
-- url     : https://prove2.me/submissions/eb2138bb-7262-4d83-ba9e-ff0573cfe038

import Mathlib
import Definitions.hex_7f.hex_53.Def_RobertsonSeymour1986_GM5_NoGridMinor
import Definitions.hex_37.hex_6a.Def_RobertsonSeymour1986_GM5_Params
import Definitions.hex_02.hex_ea.Def_RobertsonSeymour1986_GM5_IsSeparation
import Theorems.hex_d1.hex_8a.Thm_RobertsonSeymour1986_GM5_balanced_separation_of_set

open RobertsonSeymour1986.GM5

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (θ : ℕ) (hθe : Even θ) (hθ6 : 6 ≤ θ) (hG : NoGridMinor θ G) :
    ∃ V₁ V₂ : Finset V, IsSeparation G V₁ V₂ ∧ (V₁ ∩ V₂).card ≤ theta7 θ ∧
      ((V₁ \ V₂).card : ℚ) ≤ (1 - (theta8 θ : ℚ)⁻¹) * (Fintype.card V : ℚ) ∧
      ((V₂ \ V₁).card : ℚ) ≤ (1 - (theta8 θ : ℚ)⁻¹) * (Fintype.card V : ℚ) := by
  obtain ⟨V₁, V₂, hs, hc, h1, h2⟩ :=
    balanced_separation_of_set G θ hθe hθ6 hG Finset.univ
  refine ⟨V₁, V₂, hs, hc, ?_, ?_⟩
  · simpa [Finset.inter_univ, Finset.card_univ] using h1
  · simpa [Finset.inter_univ, Finset.card_univ] using h2
