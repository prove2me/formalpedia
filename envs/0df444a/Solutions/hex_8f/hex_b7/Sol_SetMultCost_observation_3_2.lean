-- Prove2me | solution 1 for SetMultCost.observation_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:28:06.82332+00:00
-- url     : https://prove2.me/submissions/ac3788f4-97e0-4e8e-a35c-92ee318e8fa5

import Mathlib
import Definitions.hex_68.hex_29.Def_SetMultCost_RPerm
import Theorems.hex_4e.hex_45.Thm_SetMultCost_lemma_1_5

section
open scoped Classical

namespace SetMultCost

theorem chk_observation_3_2 {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) [CharP R p] {d n : ℕ}
    (hdn : d ≤ n) (X : Matrix (Fin d) (Fin n) R) :
    (∀ S : Finset (Fin d), p < S.card → ((S.card - 1).factorial : R) = 0) ∧
    RPerm X = ∑ lam ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin d)))).filter
        (fun lam => ∀ S ∈ lam.parts, S.card ≤ p), binetMincTerm X lam := by
  have hz : ∀ S : Finset (Fin d), p < S.card → ((S.card - 1).factorial : R) = 0 := by
    intro S hS
    rw [(CharP.cast_eq_zero_iff R p _)]
    exact hp.dvd_factorial.mpr (by omega)
  refine ⟨hz, ?_⟩
  rw [SetMultCost.lemma_1_5 hdn X]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro lam _ hlam
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hlam
  obtain ⟨S, hS, hlt⟩ := hlam
  unfold binetMincTerm
  rw [Finset.prod_eq_zero hS]
  · simp
  · rw [hz S hlt]; simp

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_observation_3_2 := @SetMultCost.chk_observation_3_2
