-- Prove2me | solution 1 for ElliottHalberstam.sum_divisors_pow_sub_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.980033+00:00
-- url     : https://prove2.me/submissions/8e6a76de-6f78-49a5-b5ad-56c0c753e6a3

import Mathlib
import Theorems.hex_80.hex_98.Thm_ElliottHalberstam_card_divisors_le_two_mul_sqrt
import Theorems.hex_19.hex_30.Thm_ElliottHalberstam_add_pow_le_pow_add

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
theorem solution {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by
  set F := {p ∈ Icc 1 y ×ˢ Icc 1 y | p.1 < p.2} with hF
  have h0 : ∑ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors =
      ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors := by
    refine sum_filter_of_ne fun p _ hne ↦ ?_
    by_contra hlt
    have : p.2 ^ k - p.1 ^ k = 0 :=
      Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (not_lt.1 hlt) k)
    simp [this] at hne
  rw [← h0]
  -- each term
  have hterm : ∀ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 2) * #(p.2 - p.1).divisors := by
    intro p hp
    simp only [hF, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, h1y⟩, h2, h2y⟩, hlt⟩ := hp
    set u := p.2 - p.1 with hu
    have hupos : 0 < u := by omega
    obtain ⟨G, hG⟩ : u ∣ p.2 ^ k - p.1 ^ k := Nat.sub_dvd_pow_sub_pow _ _ _
    have hGle : G ≤ k * y ^ (k - 1) := by
      have h := add_pow_le_pow_add p.1 u k
      have e : p.1 + u = p.2 := by omega
      rw [e] at h
      have h' : u * G ≤ u * (k * p.2 ^ (k - 1)) := by
        rw [← hG]; rw [Nat.sub_le_iff_le_add]; linarith
      exact (Nat.le_of_mul_le_mul_left h' hupos).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2y _))
    have hy : 1 ≤ y := by omega
    have hGsq : G ≤ (k * y ^ (k - 2)) ^ 2 := by
      refine hGle.trans ?_
      rw [mul_pow, ← pow_mul]
      have hk2 : k ≤ k ^ 2 := by nlinarith
      exact Nat.mul_le_mul hk2 (Nat.pow_le_pow_right hy (by omega))
    have hsqrt : Nat.sqrt G ≤ k * y ^ (k - 2) := by
      have := Nat.sqrt_le_sqrt hGsq
      rwa [Nat.sqrt_eq'] at this
    calc #(p.2 ^ k - p.1 ^ k).divisors = #(u * G).divisors := by rw [hG]
      _ ≤ #u.divisors * #G.divisors := card_divisors_mul_le _ _
      _ ≤ #u.divisors * (2 * (k * y ^ (k - 2))) :=
          Nat.mul_le_mul_left _ ((card_divisors_le_two_mul_sqrt G).trans
            (Nat.mul_le_mul_left _ hsqrt))
      _ = 2 * k * y ^ (k - 2) * #u.divisors := by ring
  set φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 - p.1) with hφ
  have hinj : Set.InjOn φ F := by
    intro p hp p' hp' h
    rw [mem_coe, hF, mem_filter, mem_product, mem_Icc, mem_Icc] at hp hp'
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  have hsum : ∑ p ∈ F, #(p.2 - p.1).divisors ≤ y * ∑ u ∈ Icc 1 y, #u.divisors := by
    calc ∑ p ∈ F, #(p.2 - p.1).divisors = ∑ w ∈ F.image φ, #w.2.divisors :=
          (sum_image (f := fun w : ℕ × ℕ ↦ #w.2.divisors) hinj).symm
      _ ≤ ∑ w ∈ Icc 1 y ×ˢ Icc 1 y, #w.2.divisors := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
          simp only [hF, mem_filter, mem_product, mem_Icc] at hp
          simp only [hφ, mem_product, mem_Icc]
          omega
      _ = y * ∑ u ∈ Icc 1 y, #u.divisors := by
          simp [sum_product]
  calc ∑ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors
      ≤ ∑ p ∈ F, 2 * k * y ^ (k - 2) * #(p.2 - p.1).divisors := sum_le_sum hterm
    _ = 2 * k * y ^ (k - 2) * ∑ p ∈ F, #(p.2 - p.1).divisors := by rw [mul_sum]
    _ ≤ 2 * k * y ^ (k - 2) * (y * ∑ u ∈ Icc 1 y, #u.divisors) := Nat.mul_le_mul_left _ hsum
    _ = 2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by
        have : y ^ (k - 1) = y ^ (k - 2) * y := by rw [← pow_succ]; congr 1; omega
        rw [this]; ring
