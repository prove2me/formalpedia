-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.sumList_le_pred_if_zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:11:58.285934+00:00
-- url     : https://prove2.me/submissions/18c8187d-57e1-42ca-8def-c76a1cd56396

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_96.hex_f9.Thm_GoodSlopesFiniteRingsCore_sumList_le_len_mul_bound

open GoodSlopesFiniteRingsCore

theorem solution (xs : List Nat) (B : Nat)
    (hle : ∀ x ∈ xs, x ≤ B) (hzero : 0 ∈ xs) :
    sumList xs ≤ (xs.length - 1) * B := by
  induction xs with
  | nil => cases hzero
  | cons a t ih =>
    simp only [sumList, List.length_cons, Nat.add_sub_cancel]
    cases hzero with
    | head =>
      simp only [Nat.zero_add]
      exact sumList_le_len_mul_bound t B (fun x hx => hle x (List.mem_cons_of_mem 0 hx))
    | tail _ hmem =>
      have ht_pos : 1 ≤ t.length := by
        cases t with
        | nil => cases hmem
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have ha : a ≤ B := hle a (List.mem_cons_self ..)
      have ht : sumList t ≤ (t.length - 1) * B :=
        ih (fun x hx => hle x (List.mem_cons_of_mem a hx)) hmem
      have hsum : a + sumList t ≤ B + (t.length - 1) * B := Nat.add_le_add ha ht
      have hmul : B + (t.length - 1) * B = t.length * B := by
        have h1 : B + (t.length - 1) * B = (1 + (t.length - 1)) * B := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [h1, Nat.add_comm 1 (t.length - 1), Nat.sub_add_cancel ht_pos]
      rw [← hmul]
      exact hsum
