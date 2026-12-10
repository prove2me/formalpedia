-- Prove2me | solution 1 for seed_bb1_collatz_three_mod_four_bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:20.88466+00:00
-- url     : https://prove2.me/submissions/de244f93-5005-40c6-97f6-41c4b899a80e

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution
    (h3 : ∀ k : Nat, ∃ t : Nat, (step^[t]) (4*k+3) = 1) :
    ∀ n : Nat, 0 < n → ∃ t : Nat, (step^[t]) n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4*k ∨ n = 4*k+1 ∨ n = 4*k+2 ∨ n = 4*k+3 :=
      ⟨n/4, by omega⟩
    · have hs : step (4*k) = 2*k := by
        unfold step; rw [if_pos ⟨2*k, by ring⟩]; omega
      obtain ⟨t, ht⟩ := ih (2*k) (by omega) (by omega)
      exact ⟨t+1, by rw [Function.iterate_succ_apply, hs, ht]⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, rfl⟩
      have h1 : step (4*k+1) = 12*k+4 := by
        unfold step; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨2*k, by ring⟩)]; ring
      have h2 : step (12*k+4) = 6*k+2 := by
        unfold step; rw [if_pos ⟨6*k+2, by ring⟩]; omega
      have h3' : step (6*k+2) = 3*k+1 := by
        unfold step; rw [if_pos ⟨3*k+1, by ring⟩]; omega
      obtain ⟨t, ht⟩ := ih (3*k+1) (by omega) (by omega)
      refine ⟨t+3, ?_⟩
      rw [Function.iterate_add_apply]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [h1, h2, h3', ht]
    · have hs : step (4*k+2) = 2*k+1 := by
        unfold step; rw [if_pos ⟨2*k+1, by ring⟩]; omega
      obtain ⟨t, ht⟩ := ih (2*k+1) (by omega) (by omega)
      exact ⟨t+1, by rw [Function.iterate_succ_apply, hs, ht]⟩
    · exact h3 k
