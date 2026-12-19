-- Prove2me | solution 1 for AutobidInapprox.two_bidder_exact_ros
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:55.362438+00:00
-- url     : https://prove2.me/submissions/1bee544a-8319-4019-af4d-d9e378c2e0aa

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace TBE

def I (a b M : ℝ) : Instance (Fin 2) (Fin 1) :=
  Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0)

lemma ho_le {N S : Type} [Fintype N] [Fintype S] (J : Instance N S) (mm : N → ℝ) (i : N)
    (j : S) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i', i' ≠ i → J.bid mm i' j ≤ B) :
    J.highestOther mm i j ≤ B := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le B).2 ⟨hB, fun k hk => h k ?_⟩
  simp at hk; exact hk

lemma one_of_ne (i' : Fin 2) (h : i' ≠ 0) : i' = 1 := by
  fin_cases i'
  · exact absurd rfl h
  · rfl

lemma zero_of_ne (i' : Fin 2) (h : i' ≠ 1) : i' = 0 := by
  fin_cases i'
  · rfl
  · exact absurd rfl h

/-- One round, one autobidder: payment at most value. -/
lemma round_ros (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hnc : M * b < a ∨ M * a < b)
    (mm : Fin 2 → ℝ) (xx : Fin 2 → Fin 1 → ℝ) (hm : ∀ i, 1 ≤ mm i ∧ mm i ≤ M)
    (hx : ∀ i j, 0 ≤ xx i j) (htop : ∀ i j, 0 < xx i j → (I a b M).IsTopBid mm i j)
    (i : Fin 2) :
    ∑ j, xx i j * (I a b M).highestOther mm i j ≤ ∑ j, xx i j * (I a b M).val i j := by
  simp only [Fin.sum_univ_one]
  have bid0 : (I a b M).bid mm 0 0 = mm 0 * a := rfl
  have bid1 : (I a b M).bid mm 1 0 = mm 1 * b := rfl
  have v0 : (I a b M).val 0 0 = a := rfl
  have v1 : (I a b M).val 1 0 = b := rfl
  rcases (hx i 0).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  have ht := htop i 0 hpos
  have hm0 := hm 0
  have hm1 := hm 1
  apply mul_le_mul_of_nonneg_left _ (hx i 0)
  fin_cases i
  · -- autobidder 0 is a top bidder
    have h10 := ht 1
    simp only [Fin.zero_eta] at h10 ⊢
    rw [bid1, bid0] at h10
    rcases hnc with hnc | hnc
    · rw [v0]
      refine ho_le _ mm 0 0 a ha.le (fun i' hi' => ?_)
      rw [one_of_ne i' hi', bid1]; nlinarith
    · exfalso; nlinarith
  · have h01 := ht 0
    simp only [Fin.mk_one] at h01 ⊢
    rw [bid0, bid1] at h01
    rcases hnc with hnc | hnc
    · exfalso; nlinarith
    · rw [v1]
      refine ho_le _ mm 1 0 b hb.le (fun i' hi' => ?_)
      rw [zero_of_ne i' hi', bid0]; nlinarith

end TBE

theorem solution (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 ≤ M)
    (hnc : M * b < a ∨ M * a < b) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → Fin 2 → ℝ)
    (x : ℕ → Fin 2 → Fin 1 → ℝ)
    (hseq : (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
      Instance (Fin 2) (Fin 1)).IsAuctionSeq T m x) :
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
      Instance (Fin 2) (Fin 1)).IsSecondPriceSeq T 0 m x := by
  change (TBE.I a b M).IsSecondPriceSeq T 0 m x
  change (TBE.I a b M).IsAuctionSeq T m x at hseq
  refine ⟨hT, hseq, fun i => ?_⟩
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * (TBE.I a b M).highestOther (m t) i j ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * (TBE.I a b M).val i j := by
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨hm, hx, htop, -⟩ := hseq t ht
    exact TBE.round_ros a b M ha hb hnc (m t) (x t) hm (fun i j => (hx i j).1) htop i
  have hT0 : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsum hT0
  linarith
