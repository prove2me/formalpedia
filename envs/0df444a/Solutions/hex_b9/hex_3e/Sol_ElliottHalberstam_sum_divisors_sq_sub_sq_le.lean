-- Prove2me | solution 1 for ElliottHalberstam.sum_divisors_sq_sub_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.377386+00:00
-- url     : https://prove2.me/submissions/c8738af7-293b-44f8-8c78-aef8f0067101

import Mathlib

section
open Finset

namespace ElliottHalberstam

/-- `d(ab) ≤ d(a) d(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) : #(a * b).divisors ≤ #a.divisors * #b.divisors := by
  rw [Nat.divisors_mul]
  exact card_mul_le

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤
      (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by
  set F := {p ∈ Icc 1 y ×ˢ Icc 1 y | p.1 < p.2} with hF
  have h0 : ∑ p ∈ F, #(p.2 ^ 2 - p.1 ^ 2).divisors =
      ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors := by
    refine sum_filter_of_ne fun p _ hne ↦ ?_
    by_contra hlt
    have : p.2 ^ 2 - p.1 ^ 2 = 0 :=
      Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (not_lt.1 hlt) 2)
    simp [this] at hne
  rw [← h0]
  set g : ℕ × ℕ → ℕ := fun w ↦ #w.1.divisors * #w.2.divisors with hg
  set φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 - p.1, p.2 + p.1) with hφ
  have hinj : Set.InjOn φ F := by
    intro p hp p' hp' h
    rw [mem_coe, hF, mem_filter, mem_product, mem_Icc, mem_Icc] at hp hp'
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  calc ∑ p ∈ F, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤ ∑ p ∈ F, g (φ p) := by
        refine sum_le_sum fun p _ ↦ ?_
        rw [Nat.sq_sub_sq, mul_comm]
        exact card_divisors_mul_le _ _
    _ = ∑ w ∈ F.image φ, g w := (sum_image hinj).symm
    _ ≤ ∑ w ∈ Icc 1 (2 * y) ×ˢ Icc 1 (2 * y), g w := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
        simp only [hF, mem_filter, mem_product, mem_Icc] at hp
        simp only [hφ, mem_product, mem_Icc]
        omega
    _ = (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by
        rw [sum_product, sq, sum_mul_sum]
