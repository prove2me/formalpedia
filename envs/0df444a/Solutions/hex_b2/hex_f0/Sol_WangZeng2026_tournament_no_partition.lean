-- Prove2me | solution 1 for WangZeng2026.tournament_no_partition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:20:12.866703+00:00
-- url     : https://prove2.me/submissions/030782af-028c-4da0-b184-15ebe4394f29

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib
namespace WangZeng2026

open Finset

theorem _root_.solution (k : ℕ) : ¬ HasPartition (tournament k) k 1 := by
  haveI : NeZero (2*k+3) := ⟨by omega⟩
  have hl : Loopless (tournament k) := by intro x h; simp [tournament] at h
  have ha : ∀ x y, tournament k x y → ¬ tournament k y x := by
    intro x y h1 h2
    simp only [tournament, Finset.mem_Icc] at h1 h2
    have key : (y - x) + (x - y) = (0 : Fin (2*k+3)) := by abel
    have hv := congrArg Fin.val key
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    omega
  have gen : ∀ (S : Finset (Fin (2*k+3))), S.Nonempty → ∀ d, MinOutGE (tournament k) S d → 2 * d + 1 ≤ S.card := by
    intro S hS d hd
    classical
    set A := (S ×ˢ S).filter (fun p : Fin (2*k+3) × Fin (2*k+3) => tournament k p.1 p.2) with hA
    have hc : A.card = ∑ v ∈ S, outIn (tournament k) v S := by
      simp only [hA, Finset.card_filter, Finset.sum_product, outIn]
    have h1 : S.card * d ≤ A.card := by
      rw [hc]
      calc S.card * d = ∑ v ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => hd v hv)
    have h2 : 2 * A.card ≤ S.card * S.card - S.card := by
      have hsw : (A.image Prod.swap).card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
      have hdisj : Disjoint A (A.image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        rw [Finset.mem_image] at h2
        obtain ⟨q, hq, rfl⟩ := h2
        rw [hA, Finset.mem_filter] at h1 hq
        exact ha _ _ hq.2 h1.2
      have hsub : A ∪ A.image Prod.swap ⊆ S.offDiag := by
        intro p hp
        rw [Finset.mem_union] at hp
        rw [Finset.mem_offDiag]
        rcases hp with hp | hp
        · rw [hA, Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨hp.1.1, hp.1.2, fun h => hl p.1 (by have := hp.2; rwa [← h] at this)⟩
        · rw [Finset.mem_image] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          rw [hA, Finset.mem_filter, Finset.mem_product] at hq
          exact ⟨hq.1.2, hq.1.1, fun h => hl q.1 (by have := hq.2; have h' : q.2 = q.1 := h; rwa [h'] at this)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hsw, Finset.offDiag_card] at this
      omega
    have hpos : 0 < S.card := hS.card_pos
    have h3 : S.card * (2 * d) ≤ S.card * (S.card - 1) := by
      calc S.card * (2 * d) = 2 * (S.card * d) := by ring
      _ ≤ 2 * A.card := by omega
      _ ≤ S.card * S.card - S.card := h2
      _ = S.card * (S.card - 1) := by rw [Nat.mul_sub, mul_one]
    have := Nat.le_of_mul_le_mul_left h3 hpos
    omega
  rintro ⟨R, hR, hB, h1, h2⟩
  have a1 := gen R hR k h1
  have a2 := gen _ hB 1 h2
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end WangZeng2026

