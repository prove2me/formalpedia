-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.z_error_le_phi_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:20.5609+00:00
-- url     : https://prove2.me/submissions/4678a1fe-37b3-4692-9b8c-35f5a433c0a3

import Mathlib

set_option autoImplicit false

theorem solution (cls out Q : Finset (ℤ × ℤ)) (c : ℤ) (hout : out ⊆ cls) (hQ : Q ⊆ cls) :
    0 ≤ ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
        (Q.filter (fun x => x.1 + x.2 = c)).card ∧
      ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
          (Q.filter (fun x => x.1 + x.2 = c)).card ≤
        ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by
  set Qn := Q.filter (fun x => x.1 + x.2 ≠ c) with hQn
  have hsplit : (Q.filter (fun x => x.1 + x.2 = c)).card + Qn.card = Q.card := by
    rw [hQn]
    simpa only [ne_eq] using Finset.card_filter_add_card_filter_not (s := Q)
      (p := fun x => x.1 + x.2 = c)
  have hinter : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) = Qn ∩ out := by
    ext x; simp only [hQn, Finset.mem_filter, Finset.mem_inter]; tauto
  have hdiff : (Qn \ out).card + (Qn ∩ out).card = Qn.card := Finset.card_sdiff_add_card_inter _ _
  have hkey : ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
      (Q.filter (fun x => x.1 + x.2 = c)).card = (Qn \ out).card := by
    rw [hinter]; omega
  rw [hkey]
  refine ⟨by positivity, ?_⟩
  have hsub : Qn \ out ⊆ (cls \ out).filter (fun x => x.1 + x.2 ≠ c) := by
    intro x hx
    simp only [hQn, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨⟨hQ hx.1.1, hx.2⟩, hx.1.2⟩
  have h1 : ((Qn \ out).card : ℤ) ≤ ((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card := by
    exact_mod_cast Finset.card_le_card hsub
  refine h1.trans ?_
  rw [← Finset.sum_sdiff hout, add_sub_cancel_right]
  calc (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ)
      = ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (1 : ℤ) := by simp
    _ ≤ ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (x.1 + x.2 - c) ^ 2 := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hne : x.1 + x.2 - c ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hx).2
        have : 0 < (x.1 + x.2 - c) ^ 2 := by positivity
        omega
    _ ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
