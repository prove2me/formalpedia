-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certified_iff_clean_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:44:27.625468+00:00
-- url     : https://prove2.me/submissions/7c1702dd-cbef-446b-a141-65b170c847c4

import Mathlib
set_option autoImplicit false
theorem solution (cls out : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hout : out ⊆ cls.filter (fun x => x.1 + x.2 ∉ marked)) :
    (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ↔
      (∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) ∧
        (∀ x ∈ cls, x.1 + x.2 ∉ marked → x.1 + x.2 ≠ c → x ∈ out) := by
  have h : out ⊆ cls := hout.trans (Finset.filter_subset _ _)
  have hs := Finset.sum_sdiff (f := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2) h
  have hnn : 0 ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have key : (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ↔
      ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c := by
    constructor
    · intro heq x hx hxo
      have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at h0
      have := h0 x (Finset.mem_sdiff.mpr ⟨hx, hxo⟩)
      have : x.1 + x.2 - c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · intro hall
      have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [hall x hx.1 hx.2]; ring
      linarith
  rw [key]
  constructor
  · intro hall
    refine ⟨fun x hx hm => ?_, fun x hx _ hne => ?_⟩
    · apply hall x hx
      intro hxo
      have := hout hxo
      rw [Finset.mem_filter] at this
      exact this.2 hm
    · by_contra hxo
      exact hne (hall x hx hxo)
  · rintro ⟨hclean, hcov⟩ x hx hxo
    by_cases hm : x.1 + x.2 ∈ marked
    · exact hclean x hx hm
    · by_contra hne
      exact hxo (hcov x hx hm hne)
