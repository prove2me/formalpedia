-- Prove2me | solution 1 for QueueBandit.LateLower.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:52:39.762045+00:00
-- url     : https://prove2.me/submissions/ebb5d1b8-7567-4ad1-89ce-b61417501b44

import Mathlib
import Definitions.hex_b8.hex_57.Def_QueueBandit_LateLower_Instance
import Definitions.hex_38.hex_5d.Def_QueueBandit_LateLower_Dynamics
import Theorems.hex_c5.hex_25.Thm_QueueBandit_EarlyLower_lemma_19

open MeasureTheory Finset Filter
open QueueBandit.LateLower

theorem solution {U K : ℕ} (hU : 0 < U) (hUK : U ≤ K) (hK : 2 ≤ K)
    (mu : Fin U → Fin K → ℝ) (kstar : Fin U → Fin K)
    (hmu : ∀ u k, 0 ≤ mu u k ∧ mu u k ≤ 1) (hA1 : Assumption1 mu kstar)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (π : Policy U K) (hπ : IsAlphaConsistent π α) :
    ∃ τ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : Fin U, ∀ k : Fin K, k ≠ kstar u → ∀ t : ℕ, τ < t →
      invKL mu * ((1 - α) * Real.log t - Real.log (4 * K * C)) ≤
        expCount π mu u k t +
          ∑ u' ∈ univ.erase u, (if kstar u' = k then expCount π mu u' (kstar u) t else 0) := by
  obtain ⟨τ, C, hC, h⟩ :=
    QueueBandit.EarlyLower.lemma_19 hUK hK hU mu kstar hmu hA1 α hα0 hα1 π hπ
  refine ⟨τ, C, hC, fun u k hk t ht => ?_⟩
  have := h u k hk t ht
  rwa [Finset.filter_ne' univ u] at this
