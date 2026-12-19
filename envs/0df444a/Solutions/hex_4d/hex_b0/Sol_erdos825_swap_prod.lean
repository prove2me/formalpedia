-- Prove2me | solution 1 for erdos825_swap_prod
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:08.037681+00:00
-- url     : https://prove2.me/submissions/181fd1cf-b961-408a-9ccc-74c6e8a1cbfc

import Mathlib

open Finset BigOperators

theorem solution (S : Finset ℕ) (X s s' : ℕ) (hX : 0 < X)
    (hS : ∀ x ∈ S, X ≤ x ∧ x < 2 * X)
    (hs : s ∈ S) (hs'S : s' ∉ S) (hs'X : X ≤ s') (hlt : s' < s) :
    ∏ x ∈ insert s' (S.erase s), x < ∏ x ∈ S, x ∧
      ∏ x ∈ S, x < 2 * ∏ x ∈ insert s' (S.erase s), x := by
  have hne : s' ∉ S.erase s := fun h => hs'S (mem_of_mem_erase h)
  have hP : 0 < ∏ x ∈ S.erase s, x :=
    prod_pos (fun x hx => by have := (hS x (mem_of_mem_erase hx)).1; omega)
  have h1 : ∏ x ∈ insert s' (S.erase s), x = s' * ∏ x ∈ S.erase s, x := prod_insert hne
  have h2 : ∏ x ∈ S, x = s * ∏ x ∈ S.erase s, x := (mul_prod_erase S (fun x => x) hs).symm
  have hs2 : s < 2 * s' := by have := (hS s hs).2; omega
  rw [h1, h2]
  refine ⟨mul_lt_mul_of_pos_right hlt hP, ?_⟩
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hs2 hP
