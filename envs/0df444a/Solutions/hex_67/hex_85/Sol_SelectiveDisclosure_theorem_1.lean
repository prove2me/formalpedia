-- Prove2me | solution 1 for SelectiveDisclosure.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:34:09.827235+00:00
-- url     : https://prove2.me/submissions/b8e99625-0457-40bc-a152-1ebf0d11a0b4

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen
import Theorems.hex_c8.hex_87.Thm_SelectiveDisclosure_footnote_10
import Theorems.hex_a9.hex_7b.Thm_SelectiveDisclosure_lemma_1

open MeasureTheory SelectiveDisclosure

theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hmono : E.IsMonotone) :
    ((∀ π : Belief Θ, Induces σstar π → E.Credible (π : Θ → ℝ)) →
      ∀ p : PMF ℕ, ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
        (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar) ∧
    ((∃ π : Belief Θ, Induces σstar π ∧ ¬ E.Credible (π : Θ → ℝ)) →
      ∃ η > 0, ∃ U : Set (PMF ℕ), U.Nonempty ∧ IsProductOpen U ∧
        ∀ p ∈ U, ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
          (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν →
          senderPayoff E p σs α ≤ E.Vbar - η) := by
  have hf := footnote_10 E hA1 σstar hA2
  constructor
  · intro hcred p
    refine hf.1 (fun π hπ => ?_) p
    exact ((hf.2 hmono (π : Θ → ℝ) π.2).2 (hcred π hπ))
  · intro hnc
    obtain ⟨η, hη, n, U, hU, hn, hb⟩ := lemma_1 E hA1 σstar hA2 hnc
    exact ⟨η, hη, U, ⟨_, hn⟩, hU, hb⟩
