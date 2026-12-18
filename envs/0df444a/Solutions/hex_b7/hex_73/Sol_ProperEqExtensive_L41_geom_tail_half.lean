-- Prove2me | solution 1 for ProperEqExtensive.L41.geom_tail_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:42:37.091904+00:00
-- url     : https://prove2.me/submissions/2362326e-64db-46fc-8953-aae2813722b5

import Mathlib

namespace ProperEqExtensive
namespace GT

theorem gt_main (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 3) (k : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, k < j) :
    θ ^ k / 2 ≤ θ ^ k - ∑ j ∈ S, θ ^ j := by
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, θ ^ (k + 1 + j) ≤ θ ^ k / 2 := by
    intro n
    have hθ1 : θ < 1 := by linarith
    have h1θ : 0 < 1 - θ := by linarith
    have hs : ∑ j ∈ Finset.range n, θ ^ (k + 1 + j) = θ ^ (k + 1) * ∑ j ∈ Finset.range n, θ ^ j := by
      rw [Finset.mul_sum]; congr 1; ext j; rw [pow_add]
    rw [hs]
    have hg : (∑ j ∈ Finset.range n, θ ^ j) * (1 - θ) = 1 - θ ^ n := by
      have := geom_sum_mul θ n
      rw [← neg_sub θ 1, mul_neg, this]; ring
    have hgle : ∑ j ∈ Finset.range n, θ ^ j ≤ 1 / (1 - θ) := by
      rw [le_div_iff₀ h1θ, hg]; linarith [pow_nonneg h0 n]
    have hk : 0 ≤ θ ^ k := pow_nonneg h0 k
    calc θ ^ (k + 1) * ∑ j ∈ Finset.range n, θ ^ j ≤ θ ^ (k + 1) * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hgle (pow_nonneg h0 _)
      _ = θ ^ k * (θ / (1 - θ)) := by rw [pow_succ]; ring
      _ ≤ θ ^ k * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ hk
          rw [div_le_iff₀ h1θ]; linarith
      _ = θ ^ k / 2 := by ring
  have himg : ∑ j ∈ S, θ ^ j = ∑ i ∈ S.image (fun j => j - (k + 1)), θ ^ (k + 1 + i) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have := hS j hj
      congr 1; omega
    · intro a ha b hb hab
      have := hS a ha; have := hS b hb
      simp only at hab; omega
  have hsub : S.image (fun j => j - (k + 1)) ⊆ Finset.range (S.sup id + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    omega
  have hle : ∑ i ∈ S.image (fun j => j - (k + 1)), θ ^ (k + 1 + i) ≤
      ∑ i ∈ Finset.range (S.sup id + 1), θ ^ (k + 1 + i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg h0 _)
  have := hgeom (S.sup id + 1)
  linarith
end GT
end ProperEqExtensive

theorem solution (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 3) (k : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, k < j) : θ ^ k / 2 ≤ θ ^ k - ∑ j ∈ S, θ ^ j :=
  ProperEqExtensive.GT.gt_main θ h0 h1 k S hS
