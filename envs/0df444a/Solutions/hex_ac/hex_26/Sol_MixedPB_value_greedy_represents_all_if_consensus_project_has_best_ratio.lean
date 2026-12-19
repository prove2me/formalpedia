-- Prove2me | solution 1 for MixedPB.value_greedy_represents_all_if_consensus_project_has_best_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:44:14.618038+00:00
-- url     : https://prove2.me/submissions/4cb8987f-9784-46dd-9428-c12086bf48db

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

namespace MixedPB
namespace VGConsensus

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma vg_mono (I : Instance n P) {μ : P → ℝ} {B : ℝ} {S T : Finset P}
    (h : ValueGreedyRun I μ B S T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | step S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma full_of_card (I : Instance n P) (p : P) (h : n ≤ (supporters I p).card) :
    supporters I p = Finset.univ := by
  apply Finset.eq_univ_of_card
  have : (supporters I p).card ≤ n := by
    have := Finset.card_le_univ (supporters I p); rwa [Fintype.card_fin] at this
  rw [Fintype.card_fin]; omega

lemma covered (I : Instance n P) (p : P) (hp : supporters I p = Finset.univ) (T : Finset P)
    (hT : p ∈ T) (i : Fin n) : (I.approvals i ∩ T).Nonempty := by
  have hi : i ∈ supporters I p := by rw [hp]; simp
  simp only [supporters, Finset.mem_filter] at hi
  exact ⟨p, Finset.mem_inter.mpr ⟨hi.2, hT⟩⟩

end VGConsensus
end MixedPB

open MixedPB MixedPB.VGConsensus in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q)
    (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (hratio : ∀ q, μ q / I.cost q ≤ μ y / I.cost y)
    (T : Finset P) (hT : ValueGreedyRun I μ I.budget ∅ T) :
    ∀ i, (I.approvals i ∩ T).Nonempty := by
  have hcardy : ((supporters I y).card : ℝ) = n := by rw [hy]; simp
  have haffy : AffordableAt I I.budget ∅ y := ⟨by simp, by simpa [costSet] using hcost⟩
  cases hT with
  | stop _ hstop => exact absurd haffy.2 (not_le.mpr (hstop y (by simp)))
  | step _ _ p _ hmax hrest =>
    have h1 := hmax y haffy
    unfold projectValue at h1
    rw [hcardy] at h1
    have hr : 0 < μ p / I.cost p := div_pos (hμ p) (I.cost_pos p)
    have h2 : (n : ℝ) * (μ p / I.cost p) ≤ (supporters I p).card * (μ p / I.cost p) := by
      calc (n : ℝ) * (μ p / I.cost p) ≤ n * (μ y / I.cost y) :=
            mul_le_mul_of_nonneg_left (hratio p) (Nat.cast_nonneg n)
        _ = n * μ y / I.cost y := by ring
        _ ≤ (supporters I p).card * μ p / I.cost p := h1
        _ = _ := by ring
    have h3 : (n : ℝ) ≤ (supporters I p).card := le_of_mul_le_mul_right h2 hr
    exact covered I p (full_of_card I p (by exact_mod_cast h3)) T (vg_mono I hrest (by simp))
