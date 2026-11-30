-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_8_dihedral_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:29:52.044157+00:00
-- url     : https://prove2.me/submissions/c618b91a-b53d-4c5c-9d13-5b39776ef777

import Mathlib

set_option autoImplicit false

theorem solution
    (α β γ q : ℂ) (hβ : β ≠ 0) (hq : q ≠ 0) (hq2 : q ^ 2 = γ / β) :
    (!![q, 0; 0, 1]).transpose * !![0, 1; 1, 0] * !![q, 0; 0, 1] = q • !![0, 1; 1, 0] ∧
    !![q, 0; 0, 1] * !![1, 0; 0, -1] = !![1, 0; 0, -1] * !![q, 0; 0, 1] ∧
    !![q, 0; 0, 1] * !![α, β; γ, α] = !![α, q * β; q * β, α] * !![q, 0; 0, 1] ∧
    q * β = γ / q ∧
    (∀ δ : ℂ, !![α, δ; δ, α] * !![1, 1; 1, -1] = !![1, 1; 1, -1] * !![α + δ, 0; 0, α - δ]) ∧
    (∀ δ : ℂ, α + δ ≠ 0 →
      !![α, δ; δ, α] = (α + δ) • ((1 / 2 : ℂ) • !![1 + (α - δ) / (α + δ), 1 - (α - δ) / (α + δ);
        1 - (α - δ) / (α + δ), 1 + (α - δ) / (α + δ)])) ∧
    (∀ s t : ℂ, ((1 / 2 : ℂ) • !![1 + s, 1 - s; 1 - s, 1 + s]) * ((1 / 2 : ℂ) • !![1 + t, 1 - t; 1 - t, 1 + t]) =
      (1 / 2 : ℂ) • !![1 + s * t, 1 - s * t; 1 - s * t, 1 + s * t]) := by
  have hqb : q * β = γ / q := by
    rw [eq_div_iff hq]
    have : γ = q ^ 2 * β := by rw [hq2]; field_simp
    rw [this]; ring
  refine ⟨?_, ?_, ?_, hqb, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hγ : γ = q * (q * β) := by
      have : γ = q ^ 2 * β := by rw [hq2]; field_simp
      rw [this]; ring
    subst hγ
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro δ
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro δ hδ
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · intro s t
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
