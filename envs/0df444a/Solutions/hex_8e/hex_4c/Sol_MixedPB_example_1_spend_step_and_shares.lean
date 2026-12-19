-- Prove2me | solution 1 for MixedPB.example_1_spend_step_and_shares
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:16:18.385298+00:00
-- url     : https://prove2.me/submissions/4c61ccda-d0f3-4ccd-a038-002905b91495

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB.Example1Lemma
open MixedPB

lemma costSet_eq (I : Instance 5 (Fin 6)) (Q : Finset (Fin 6)) :
    costSet I Q = ∑ i : Fin 6, if i ∈ Q then I.cost i else 0 := by
  unfold costSet
  rw [← Finset.sum_filter]
  congr 1
  ext x; simp

end MixedPB.Example1Lemma

open MixedPB MixedPB.Example1Lemma in
theorem solution (I : Instance 5 (Fin 6)) (hB : I.budget = 100)
    (hc : I.cost = ![28, 12, 45, 12, 8, 6]) :
    AvailableShare I 50 ∅ (1 / 2) ∧
    AvailableShare I 90 {0, 1} (1 / 2) ∧
    AvailableShare I 100 {0, 1, 2} (3 / 20) ∧
    ∀ Q : Finset (Fin 6), {0, 1, 2} ⊆ Q → costSet I Q ≤ 100 →
      (∀ Q' : Finset (Fin 6), {0, 1, 2} ⊆ Q' → costSet I Q' ≤ 100 → costSet I Q' ≤ costSet I Q) →
      Q = {0, 1, 2, 4, 5} := by
  have c : ∀ i, I.cost i = ![28, 12, 45, 12, 8, 6] i := fun i => by rw [hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AvailableShare; rw [hB]; simp [costSet]; norm_num
  · unfold AvailableShare; rw [hB, costSet_eq, Fin.sum_univ_six]; simp [c]; norm_num
  · unfold AvailableShare; rw [hB, costSet_eq, Fin.sum_univ_six]; simp [c]; norm_num
  · intro Q hsub hQ hopt
    have hmax := hopt {0, 1, 2, 4, 5} (by decide) (by
      rw [costSet_eq, Fin.sum_univ_six]; simp [c]; norm_num)
    have h0 : (0 : Fin 6) ∈ Q := hsub (by simp)
    have h1 : (1 : Fin 6) ∈ Q := hsub (by simp)
    have h2 : (2 : Fin 6) ∈ Q := hsub (by simp)
    rw [costSet_eq, Fin.sum_univ_six] at hQ hmax
    rw [costSet_eq, Fin.sum_univ_six] at hmax
    simp only [c, h0, h1, h2, if_true] at hQ hmax
    by_cases h3 : (3 : Fin 6) ∈ Q <;> by_cases h4 : (4 : Fin 6) ∈ Q <;>
      by_cases h5 : (5 : Fin 6) ∈ Q <;>
      simp [h3, h4, h5] at hQ hmax <;> (try norm_num at hQ) <;> (try norm_num at hmax)
    ext x
    fin_cases x <;> simp [h0, h1, h2, h3, h4, h5]
