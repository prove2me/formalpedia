-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.exact_iff_certified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:26:42.109495+00:00
-- url     : https://prove2.me/submissions/fb423af8-e3cb-42e5-bca8-bf350c5cfca5

import Mathlib
set_option autoImplicit false
theorem solution (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    ((cls.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card =
        (cls.filter (fun x => x.1 + x.2 = c)).card) ↔
      (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := cls)
    (p := fun x : ℤ × ℤ => x.1 + x.2 = c)
  have hsub : out.filter (fun x => x.1 + x.2 ≠ c) ⊆ cls.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨h hx.1, hx.2⟩
  have hs := Finset.sum_sdiff (f := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2) h
  have hnn : 0 ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  constructor
  · intro hz
    have hcard : (out.filter (fun x => x.1 + x.2 ≠ c)).card =
        (cls.filter (fun x => ¬ (x.1 + x.2 = c))).card := by omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_contra hne
      have hxc : x.1 + x.2 ≠ c := by
        intro hc; apply hne; rw [hc]; ring
      have : x ∈ cls.filter (fun x => ¬ (x.1 + x.2 = c)) := Finset.mem_filter.mpr ⟨hx.1, hxc⟩
      rw [← heq, Finset.mem_filter] at this
      exact hx.2 this.1
    linarith
  · intro hcert
    have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at h0
    have heq : out.filter (fun x => x.1 + x.2 ≠ c) = cls.filter (fun x => ¬ (x.1 + x.2 = c)) := by
      apply Finset.Subset.antisymm hsub
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨?_, hx.2⟩
      by_contra hxo
      have := h0 x (Finset.mem_sdiff.mpr ⟨hx.1, hxo⟩)
      have : x.1 + x.2 - c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      exact hx.2 (by linarith)
    rw [heq]
    omega
