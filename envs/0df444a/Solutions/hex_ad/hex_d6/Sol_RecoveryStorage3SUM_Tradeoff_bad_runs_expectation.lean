-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_runs_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:34:13.39021+00:00
-- url     : https://prove2.me/submissions/d0d6de69-ba76-4b22-ae35-1b612c44e01f

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S), (Finset.univ.filter (fun j => f j ∈ Bad)).card =
      J * (Bad.card * S.card ^ (J - 1)) := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin J, ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S), (if f j ∈ Bad then 1 else 0) =
      Bad.card * S.card ^ (J - 1) := by
    intro j
    rw [← Finset.card_filter]
    have : (Fintype.piFinset (fun _ : Fin J => S)).filter (fun f => f j ∈ Bad) =
        Fintype.piFinset (fun i => if i = j then Bad else S) := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hS, hb⟩ i
        split_ifs with h
        · subst h; exact hb
        · exact hS i
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have := h i; split_ifs at this
          · exact hB this
          · exact this
        · have := h j; rwa [if_pos rfl] at this
    rw [this, Fintype.card_piFinset]
    have e : ∀ i : Fin J, (if i = j then Bad else S).card = if i = j then Bad.card else S.card :=
      fun i => by split_ifs <;> rfl
    rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin J => i = j)).card = 1 := by
      rw [Finset.filter_eq' Finset.univ j]; simp
    have h2 : (Finset.univ.filter (fun i : Fin J => ¬ i = j)).card = J - 1 := by
      rw [Finset.filter_ne' Finset.univ j, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, pow_one]
  rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
