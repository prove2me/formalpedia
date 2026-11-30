-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.binomial_runs_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:28:29.001214+00:00
-- url     : https://prove2.me/submissions/51e1742c-b81f-4ca1-b0b1-1cff05330866

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (J k : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card = k)).card =
      J.choose k * (Bad.card ^ k * (S \ Bad).card ^ (J - k)) := by
  classical
  have heq : (Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card = k) =
      (Finset.univ.powersetCard k).biUnion (fun T : Finset (Fin J) =>
        Fintype.piFinset (fun j => if j ∈ T then Bad else S \ Bad)) := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hS, hk⟩
      refine ⟨Finset.univ.filter (fun j => f j ∈ Bad), ⟨Finset.subset_univ _, hk⟩, fun j => ?_⟩
      split_ifs with hj
      · exact (Finset.mem_filter.mp hj).2
      · rw [Finset.mem_filter] at hj
        exact Finset.mem_sdiff.mpr ⟨hS j, fun h => hj ⟨Finset.mem_univ _, h⟩⟩
    · rintro ⟨T, ⟨_, hTk⟩, hf⟩
      have hT : Finset.univ.filter (fun j => f j ∈ Bad) = T := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hf j
        split_ifs at this with hj
        · exact ⟨fun _ => hj, fun _ => this⟩
        · exact ⟨fun h => absurd h (Finset.mem_sdiff.mp this).2, fun h => absurd h hj⟩
      refine ⟨fun j => ?_, by rw [hT, hTk]⟩
      have := hf j
      split_ifs at this
      · exact hB this
      · exact (Finset.mem_sdiff.mp this).1
  rw [heq, Finset.card_biUnion]
  · have hcard : ∀ T ∈ (Finset.univ : Finset (Fin J)).powersetCard k,
        (Fintype.piFinset (fun j => if j ∈ T then Bad else S \ Bad)).card =
          Bad.card ^ k * (S \ Bad).card ^ (J - k) := by
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      rw [Fintype.card_piFinset]
      have : ∀ j : Fin J, (if j ∈ T then Bad else S \ Bad).card =
          if j ∈ T then Bad.card else (S \ Bad).card := fun j => by split_ifs <;> rfl
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_ite, Finset.prod_const,
        Finset.prod_const]
      congr 2
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hT.2]
      · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hT.2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · intro T _ T' _ hTT'
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hf'
    rw [Fintype.mem_piFinset] at hf hf'
    apply hTT'
    ext j
    have h1 := hf j
    have h2 := hf' j
    constructor
    · intro hj
      rw [if_pos hj] at h1
      by_contra hj'
      rw [if_neg hj'] at h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    · intro hj
      rw [if_pos hj] at h2
      by_contra hj'
      rw [if_neg hj'] at h1
      exact (Finset.mem_sdiff.mp h1).2 h2
