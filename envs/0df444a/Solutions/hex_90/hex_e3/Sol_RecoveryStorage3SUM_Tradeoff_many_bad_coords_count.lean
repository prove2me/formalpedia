-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.many_bad_coords_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:22:35.340436+00:00
-- url     : https://prove2.me/submissions/53d63e10-89b9-433d-8d14-7a138eb79713

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (J k : ℕ) (S Bad : Finset α) :
    ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card ≤
      J.choose k * (Bad.card ^ k * S.card ^ (J - k)) := by
  classical
  -- each such tuple is bad on some k-subset T
  have hcover : (Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card) ⊆
      (Finset.univ.powersetCard k).biUnion (fun T : Finset (Fin J) =>
        Fintype.piFinset (fun j => if j ∈ T then Bad else S)) := by
    intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
    obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq hf.2
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨T, ⟨Finset.subset_univ _, hTk⟩, fun j => ?_⟩
    split_ifs with hj
    · exact (Finset.mem_filter.mp (hT hj)).2
    · exact hf.1 j
  have hcard : ∀ T ∈ (Finset.univ : Finset (Fin J)).powersetCard k,
      (Fintype.piFinset (fun j => if j ∈ T then Bad else S)).card =
        Bad.card ^ k * S.card ^ (J - k) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Fintype.card_piFinset]
    have : ∀ j : Fin J, (if j ∈ T then Bad else S).card = if j ∈ T then Bad.card else S.card :=
      fun j => by split_ifs <;> rfl
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hT.2]
    · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT.2]
  calc _ ≤ ((Finset.univ.powersetCard k).biUnion (fun T : Finset (Fin J) =>
        Fintype.piFinset (fun j => if j ∈ T then Bad else S))).card := Finset.card_le_card hcover
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin J)).powersetCard k,
        (Fintype.piFinset (fun j => if j ∈ T then Bad else S)).card := Finset.card_biUnion_le
    _ = ∑ T ∈ (Finset.univ : Finset (Fin J)).powersetCard k, Bad.card ^ k * S.card ^ (J - k) :=
        Finset.sum_congr rfl hcard
    _ = J.choose k * (Bad.card ^ k * S.card ^ (J - k)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
