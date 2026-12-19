-- Prove2me | solution 1 for ProperEqExtensive.Sec1.product_dist_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:12.994382+00:00
-- url     : https://prove2.me/submissions/bb966e49-08a7-40e1-a4c9-3f150bc3677c

import Mathlib

namespace ProperEqExtensive.Sec1

lemma expand (d : ℕ) (f g : Fin d → ℝ) :
    ∏ i, (f i + g i) = ∑ A : Finset (Fin d), (∏ i ∈ A, f i) * ∏ i ∈ Aᶜ, g i := by
  rw [Finset.prod_add]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Finset.compl_eq_univ_sdiff]

theorem product_dist_mean' (d : ℕ) (x : Fin d → ℝ) :
    (∑ A : Finset (Fin d), (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) = 1 ∧
    (∑ A : Finset (Fin d), ((∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) •
        (fun k => if k ∈ A then (1 : ℝ) else 0)) = x ∧
    ((∀ k, 0 ≤ x k ∧ x k ≤ 1) → ∀ A : Finset (Fin d), 0 ≤ (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← expand]
    simp
  · funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    -- modified product: factor `0` instead of `1 - x k` at index `k`
    let g : Fin d → ℝ := fun i => if i = k then 0 else 1 - x i
    have h1 : ∏ i, (x i + g i) = x k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have : ∏ i ∈ Finset.univ.erase k, (x i + g i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [g, Finset.ne_of_mem_erase hi]
      rw [this]; simp [g]
    rw [← h1, expand]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ≠ k := by
        intro h; subst h; simp at hi; exact hi hk
      simp [g, this]
    · rw [if_neg hk]
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_compl.2 hk) (by simp [g])
  · intro hx A
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => (hx i).1)
    · exact Finset.prod_nonneg (fun i _ => by linarith [(hx i).2])

end ProperEqExtensive.Sec1

theorem solution (d : ℕ) (x : Fin d → ℝ) :
    (∑ A : Finset (Fin d), (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) = 1 ∧
    (∑ A : Finset (Fin d), ((∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) •
        (fun k => if k ∈ A then (1 : ℝ) else 0)) = x ∧
    ((∀ k, 0 ≤ x k ∧ x k ≤ 1) → ∀ A : Finset (Fin d), 0 ≤ (∏ i ∈ A, x i) * ∏ i ∈ Aᶜ, (1 - x i)) :=
  ProperEqExtensive.Sec1.product_dist_mean' d x
