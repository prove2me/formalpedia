-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_runs_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:12.326282+00:00
-- url     : https://prove2.me/submissions/29599395-28f0-4872-b097-1f107841acd9

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S),
        (Finset.univ.filter (fun j => f j ∈ Bad)).card *
          ((Finset.univ.filter (fun j => f j ∈ Bad)).card - 1) =
      (J * J - J) * (Bad.card ^ 2 * S.card ^ (J - 2)) := by
  classical
  have hoff : ∀ f : Fin J → α, (Finset.univ.filter (fun j => f j ∈ Bad)).card *
        ((Finset.univ.filter (fun j => f j ∈ Bad)).card - 1) =
      ((Finset.univ : Finset (Fin J)).offDiag.filter
        (fun p => f p.1 ∈ Bad ∧ f p.2 ∈ Bad)).card := by
    intro f
    have : (Finset.univ : Finset (Fin J)).offDiag.filter (fun p => f p.1 ∈ Bad ∧ f p.2 ∈ Bad) =
        (Finset.univ.filter (fun j => f j ∈ Bad)).offDiag := by
      ext ⟨j, j'⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto
    rw [this, Finset.offDiag_card, Nat.mul_sub, mul_one]
  simp_rw [hoff, Finset.card_filter]
  rw [Finset.sum_comm]
  have hpair : ∀ p ∈ (Finset.univ : Finset (Fin J)).offDiag,
      ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S), (if f p.1 ∈ Bad ∧ f p.2 ∈ Bad then 1 else 0) =
        Bad.card ^ 2 * S.card ^ (J - 2) := by
    rintro ⟨j, j'⟩ hp
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    rw [← Finset.card_filter]
    have : (Fintype.piFinset (fun _ : Fin J => S)).filter (fun f => f j ∈ Bad ∧ f j' ∈ Bad) =
        Fintype.piFinset (fun i => if i = j ∨ i = j' then Bad else S) := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hS, hb, hb'⟩ i
        split_ifs with h
        · rcases h with rfl | rfl
          · exact hb
          · exact hb'
        · exact hS i
      · intro h
        refine ⟨fun i => ?_, ?_, ?_⟩
        · have := h i; split_ifs at this
          · exact hB this
          · exact this
        · have := h j; rwa [if_pos (Or.inl rfl)] at this
        · have := h j'; rwa [if_pos (Or.inr rfl)] at this
    rw [this, Fintype.card_piFinset]
    have e : ∀ i : Fin J, (if i = j ∨ i = j' then Bad else S).card =
        if i = j ∨ i = j' then Bad.card else S.card := fun i => by split_ifs <;> rfl
    rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin J => i = j ∨ i = j')).card = 2 := by
      have : Finset.univ.filter (fun i : Fin J => i = j ∨ i = j') = {j, j'} := by
        ext i; simp
      rw [this, Finset.card_pair hp]
    have h2 : (Finset.univ.filter (fun i : Fin J => ¬ (i = j ∨ i = j'))).card = J - 2 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin J)))
        (p := fun i => i = j ∨ i = j')
      rw [h1, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
