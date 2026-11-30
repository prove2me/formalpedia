-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_15_converse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:48:09.47188+00:00
-- url     : https://prove2.me/submissions/66d09907-27ad-40a6-809e-11690277c3a0

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem solution (N : ℕ) (hN : 3 ≤ N) (ok : ℂ → ℂ → Prop)
    (hok : ∀ u v : ℂ, ok u v ↔
      (u = 0 ∧ v = 0) ∨ ∃ c η : ℂ, c ≠ 0 ∧ η ^ N = 1 ∧ u = c ∧ v = -(c * η))
    (s : ℂ) (hs : s ^ N = 1) :
    (∀ u v : ℂ, ok u v → ok v u) ∧
    (∀ p lam α : ℂ, p ≠ 0 → lam ^ N = 1 → α ^ N = 1 →
      ok (p - s * (-(p * lam * α⁻¹))) (-(p * α) - s * (p * lam))) ∧
    (∀ p lam : ℂ, p ≠ 0 → lam ^ N = 1 → ok (p - s * 0) (0 - s * (p * lam))) ∧
    (∀ ρ α : ℂ, ρ ≠ 0 → α ^ N = 1 → ok (0 - s * ρ) (ρ * α - s * 0)) ∧
    ok (0 - s * 0) (0 - s * 0) := by
  have hN0 : N ≠ 0 := by omega
  have nz : ∀ z : ℂ, z ^ N = 1 → z ≠ 0 := by
    intro z hz h0; rw [h0, zero_pow hN0] at hz; exact zero_ne_one hz
  have hs0 := nz s hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rw [hok] at h ⊢
    rcases h with ⟨hu, hv⟩ | ⟨c, η, hc, hη, hu, hv⟩
    · exact Or.inl ⟨hv, hu⟩
    · right
      have hη0 := nz η hη
      refine ⟨-(c * η), η⁻¹, ?_, ?_, hv, ?_⟩
      · exact neg_ne_zero.mpr (mul_ne_zero hc hη0)
      · rw [inv_pow, hη, inv_one]
      · rw [hu]; field_simp
  · intro p lam α hp hl ha
    rw [hok]
    have ha0 := nz α ha
    by_cases h1 : 1 + s * lam * α⁻¹ = 0
    · left
      constructor
      · linear_combination p * h1
      · have e : -(p * α) - s * (p * lam) = -(p * α) * (1 + s * lam * α⁻¹) := by
          field_simp; ring
        rw [e, h1, mul_zero]
    · right
      refine ⟨p * (1 + s * lam * α⁻¹), α, mul_ne_zero hp h1, ha, by ring, ?_⟩
      field_simp
      ring
  · intro p lam hp hl
    rw [hok]; right
    refine ⟨p, s * lam, hp, by rw [mul_pow, hs, hl, one_mul], by ring, by ring⟩
  · intro ρ α hρ ha
    rw [hok]; right
    refine ⟨-(s * ρ), α * s⁻¹, neg_ne_zero.mpr (mul_ne_zero hs0 hρ), ?_, by ring, ?_⟩
    · rw [mul_pow, inv_pow, hs, ha, inv_one, one_mul]
    · field_simp
      ring
  · rw [hok]; left; constructor <;> ring
