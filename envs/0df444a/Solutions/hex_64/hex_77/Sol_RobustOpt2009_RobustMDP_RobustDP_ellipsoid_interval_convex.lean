-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.ellipsoid_interval_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:53.107003+00:00
-- url     : https://prove2.me/submissions/3f413b9b-2e7f-44c7-8117-1bc63fe00281

import Mathlib

open Matrix in
theorem solution {n : ℕ} (q lo hi : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) :
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2} ∧
    Convex ℝ {p : Fin n → ℝ | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1} := by
  have form_nonneg : ∀ z : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, z i * H i j * z j := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · have := hH.dotProduct_mulVec_pos hz
      have e : star z ⬝ᵥ (H *ᵥ z) = ∑ i, ∑ j, z i * H i j * z j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e] at this; exact this.le
  constructor
  · intro p ⟨hp, hpρ⟩ p' ⟨hp', hpρ'⟩ a b ha hb hab
    refine ⟨(convex_stdSimplex ℝ (Fin n)) hp hp' ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have key : ∑ i, ∑ j, (a * p i + b * p' i - q i) * H i j * (a * p j + b * p' j - q j) =
        a * ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) +
        b * ∑ i, ∑ j, (p' i - q i) * H i j * (p' j - q j) -
        a * b * ∑ i, ∑ j, (p i - p' i) * H i j * (p j - p' j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hb']; ring
    rw [key]
    have h0 := mul_nonneg (mul_nonneg ha hb) (form_nonneg (fun i => p i - p' i))
    have h3 : ρ ^ 2 = a * ρ ^ 2 + b * ρ ^ 2 := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hpρ ha, mul_le_mul_of_nonneg_left hpρ' hb]
  · intro p ⟨hp, hs⟩ p' ⟨hp', hs'⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · have e : lo j = a * lo j + b * lo j := by rw [← add_mul, hab, one_mul]
      have := mul_le_mul_of_nonneg_left (hp j).1 ha
      have := mul_le_mul_of_nonneg_left (hp' j).1 hb
      linarith
    · have e : hi j = a * hi j + b * hi j := by rw [← add_mul, hab, one_mul]
      have := mul_le_mul_of_nonneg_left (hp j).2 ha
      have := mul_le_mul_of_nonneg_left (hp' j).2 hb
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hs']; linarith
