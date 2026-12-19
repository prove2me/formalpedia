-- Prove2me | solution 1 for erdos825_scaled_merge
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:14.924911+00:00
-- url     : https://prove2.me/submissions/205953cf-016e-41cc-9a9c-0501b8152f05

import Mathlib

open Finset BigOperators

theorem solution (D D' : Finset ℕ) (E F E' F' c : ℕ) (hc : 0 < c) (hcF : c ≤ F + 1)
    (hdisj : Disjoint D (D'.image (fun x => c * x)))
    (h : ∀ k ≤ F, ∃ T ⊆ D, ∑ x ∈ T, x = E + k)
    (h' : ∀ k ≤ F', ∃ T' ⊆ D', ∑ x ∈ T', x = E' + k) :
    ∀ k ≤ F + c * F', ∃ T ⊆ D ∪ D'.image (fun x => c * x), ∑ x ∈ T, x = E + c * E' + k := by
  intro k hk
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, a ≤ F ∧ b ≤ F' ∧ k = a + c * b := by
    by_cases hkc : k / c ≤ F'
    · refine ⟨k % c, k / c, ?_, hkc, (Nat.mod_add_div k c).symm⟩
      have := Nat.mod_lt k hc
      omega
    · push_neg at hkc
      have hle : c * F' ≤ k :=
        calc c * F' ≤ c * (k / c) := Nat.mul_le_mul_left c hkc.le
          _ ≤ k := Nat.mul_div_le k c
      refine ⟨k - c * F', F', ?_, le_rfl, ?_⟩
      · generalize c * F' = M at hk hle ⊢
        omega
      · generalize c * F' = M at hle ⊢
        omega
  obtain ⟨T, hT, hs⟩ := h a ha
  obtain ⟨T', hT', hs'⟩ := h' b hb
  refine ⟨T ∪ T'.image (fun x => c * x),
    union_subset_union hT (image_subset_image hT'), ?_⟩
  have hd : Disjoint T (T'.image (fun x => c * x)) :=
    hdisj.mono hT (image_subset_image hT')
  have hinj : Set.InjOn (fun x => c * x) T' := fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hc hxy
  rw [sum_union hd, sum_image (fun x hx y hy hxy => hinj hx hy hxy), ← mul_sum, hs, hs']
  ring
