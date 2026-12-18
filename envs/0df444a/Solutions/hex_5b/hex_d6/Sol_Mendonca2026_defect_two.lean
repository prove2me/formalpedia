-- Prove2me | solution 1 for Mendonca2026.defect_two
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:51:05.290232+00:00
-- url     : https://prove2.me/submissions/d25b15e4-ded0-4ed5-a18e-4a7bd1baa3d4

import Theorems.hex_4a.hex_b4.Thm_Mendonca2026_multiset_recurrence
import Theorems.hex_66.hex_e4.Thm_Mendonca2026_depth_two_seeds
import Theorems.hex_2a.hex_15.Thm_Mendonca2026_defect_one
import Mathlib

open Mendonca2026 Finset

private lemma step_two (q N : ℕ) (hq : 2 ≤ q) (hN : 2 ≤ N) :
    A q (N+1) 2 = A q N 2 + 1 := by
  have hp : 2 < q^N := by
    calc
      2 < 2^2 := by decide
      _ ≤ q^N := by gcongr; omega
  rw [multiset_recurrence q N 2 hq (by decide) hp]
  have profiles : univ.filter (fun m : Fin 2 → Fin 3 =>
        ∑ a, (a.val + 1) * (m a).val = 2 ∧ ∑ a, (m a).val ≤ q) =
      {![0,1], ![2,0]} := by
    ext m
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      mem_insert, mem_singleton]
    constructor
    · intro hm
      rcases (show ((m 0).val = 0 ∧ (m 1).val = 1) ∨ ((m 0).val = 2 ∧ (m 1).val = 0) by omega) with h|h
      · left; funext a; apply Fin.ext; fin_cases a <;> simp [h.1,h.2]
      · right; funext a; apply Fin.ext; fin_cases a <;> simp [h.1,h.2]
    · rintro (rfl|rfl) <;> norm_num <;> omega
  rw [profiles, sum_insert (by decide), sum_singleton]
  simp [Fin.prod_univ_two,defect_one q N hq (by omega),Nat.multichoose_one,
    Nat.multichoose_one_right]

theorem solution :
    (∀ N : ℕ, 2 ≤ N → A 2 N 2 = N) ∧ (∀ q N : ℕ, 3 ≤ q → 1 ≤ N → A q N 2 = N - 1) := by
  constructor
  · intro N hN
    induction N, hN using Nat.le_induction with
    | base => simpa using depth_two_seeds 2 2 (by decide)
    | succ n hn ih => rw [step_two _ _ le_rfl hn, ih]
  · intro q N hq hN
    have hq' : 2 ≤ q := by omega
    by_cases h : N = 1
    · subst N
      unfold A
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
        have e := (mem_filter.mp hx).2
        rw [pow_one] at e
        omega)
    have h2 : 2 ≤ N := by omega
    clear h hN
    induction N, h2 using Nat.le_induction with
    | base => simpa [show 2 < q by omega] using depth_two_seeds q 2 hq'
    | succ n hn ih => rw [step_two _ _ hq' hn, ih]; omega
