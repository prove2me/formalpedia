-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certified_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:38.655961+00:00
-- url     : https://prove2.me/submissions/e6167252-f73f-4d85-a9fc-74e11899aecc

import Mathlib
set_option autoImplicit false
theorem solution (cls Q out : Finset (ℤ × ℤ)) (c : ℤ) (hQ : Q ⊆ cls) (hout : out ⊆ cls)
    (hcert : (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2) :
    (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
      (Q.filter (fun x => x.1 + x.2 = c)).card := by
  have hs := Finset.sum_sdiff (f := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2) hout
  have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at h0
  have hall : ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c := by
    intro x hx hxo
    have := h0 x (Finset.mem_sdiff.mpr ⟨hx, hxo⟩)
    have : x.1 + x.2 - c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have heq : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) = Q.filter (fun x => x.1 + x.2 ≠ c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨_, hq⟩, hne⟩
      exact ⟨hq, hne⟩
    · rintro ⟨hq, hne⟩
      refine ⟨⟨?_, hq⟩, hne⟩
      by_contra hxo
      exact hne (hall x (hQ hq) hxo)
  rw [heq]
  simp only [ne_eq]
  have := Finset.card_filter_add_card_filter_not (s := Q) (p := fun x : ℤ × ℤ => x.1 + x.2 = c)
  omega
