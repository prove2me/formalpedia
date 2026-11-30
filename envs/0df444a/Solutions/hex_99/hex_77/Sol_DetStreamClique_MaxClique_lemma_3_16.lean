-- Prove2me | solution 1 for DetStreamClique.MaxClique.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:18:23.514899+00:00
-- url     : https://prove2.me/submissions/52f6d2e9-e364-4ed7-b8f6-39c2fd75534a

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F3

theorem core_subset {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n)))
    (G : Graph n) (A : Tuple B) (i : Fin ℓ) :
    commonCore B π G (π.send (aliceGraph G A)) i ⊆ (A i).val := by
  intro v hv
  simp only [commonCore, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  apply hv
  simp only [projectedFiber, Finset.mem_image]
  exact ⟨A, by simp [fiber], rfl⟩

end DetStreamClique.MaxClique.Aux_F3

open DetStreamClique.MaxClique in
theorem solution {n ℓ k : ℕ} (B : BlockSystem n ℓ k) (hk : 9 ≤ k)
    {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n)))
    (G : Graph n) (A : Tuple B) (i : Fin ℓ) :
    (k : ℝ) - ((commonCore B π G (π.send (aliceGraph G A)) i).card : ℝ) ≤
      ((aliceGraph G A ⊔ bobGraph B π G (π.send (aliceGraph G A)) i (A i).val).cliqueNum : ℝ) := by
  set C := commonCore B π G (π.send (aliceGraph G A)) i with hC
  have hsub : C ⊆ (A i).val := DetStreamClique.MaxClique.Aux_F3.core_subset B π G A i
  have hcard : ((A i).val \ C).card + C.card = k := by
    rw [Finset.card_sdiff_add_card_eq_card hsub]; exact (A i).2.2
  have hcl : (aliceGraph G A ⊔ bobGraph B π G (π.send (aliceGraph G A)) i (A i).val).IsClique
      (((A i).val \ C : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hu hv
    by_cases hG : G.Adj u v
    · left
      unfold aliceGraph
      rw [SimpleGraph.iSup_adj]
      exact ⟨i, hG, hu.1, hv.1⟩
    · right
      show (Gᶜ).Adj u v ∧ u ∈ (A i).val \ C ∧ v ∈ (A i).val \ C
      refine ⟨?_, Finset.mem_sdiff.2 hu, Finset.mem_sdiff.2 hv⟩
      rw [SimpleGraph.compl_adj]; exact ⟨huv, hG⟩
  have hle := hcl.card_le_cliqueNum
  have : ((((A i).val \ C).card : ℕ) : ℝ) ≤ ((aliceGraph G A ⊔ bobGraph B π G (π.send (aliceGraph G A)) i (A i).val).cliqueNum : ℝ) := by exact_mod_cast hle
  have h2 : (((A i).val \ C).card : ℝ) + (C.card : ℝ) = k := by exact_mod_cast hcard
  linarith
