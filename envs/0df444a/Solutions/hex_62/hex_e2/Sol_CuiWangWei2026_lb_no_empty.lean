-- Prove2me | solution 1 for CuiWangWei2026.lb_no_empty
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:28.333951+00:00
-- url     : https://prove2.me/submissions/f4021220-6f78-4621-a91d-3aa54bf69557

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (n m : ℕ) (hnm : n < m) (high : Fin n → Fin m → Bool)
    (X : Fin n → Finset (Fin m)) (hX : IsCompleteAlloc X) (hE : IsEFX (lbVal n m high) X) :
    ∀ i, (X i).Nonempty := by
  intro i
  rw [Finset.nonempty_iff_ne_empty]
  intro hXi
  obtain ⟨hA, hC⟩ := hX
  have hU : Finset.univ.biUnion X = Finset.univ := Finset.eq_univ_of_forall (fun g => by
    obtain ⟨j, hj⟩ := hC g; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  have hcard : ∑ j, (X j).card = m := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => hA hab), hU, Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, hj⟩ : ∃ j, 2 ≤ (X j).card := by
    by_contra hcon
    push_neg at hcon
    have : ∑ j, (X j).card ≤ ∑ j : Fin n, 1 := Finset.sum_le_sum (fun j _ => by have := hcon j; omega)
    simp at this; omega
  obtain ⟨g, hg⟩ : (X j).Nonempty := Finset.card_pos.mp (by omega)
  have h := hE i j g hg
  rw [hXi] at h
  have hm2 : 2 ≤ m := by have := i.2; omega
  have hpos : (X j).erase g ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, Finset.card_erase_of_mem hg]; omega
  have hm2' : (2:ℝ) ≤ m := by exact_mod_cast hm2
  simp only [lbVal, hpos, if_false, if_true] at h
  split_ifs at h <;> linarith


