-- Prove2me | solution 1 for LenstraIP.Rounding.ball_subset_model_simplex
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:32.375455+00:00
-- url     : https://prove2.me/submissions/9a7ee218-4513-4dfb-a0dd-71be084b8d30

import Mathlib
import Definitions.hex_f0.hex_86.Def_LenstraIP_Rounding_SimplexData

open LenstraIP.Rounding

private lemma dist_sq_to_centroid {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : ∑ j, x j = 1) :
    dist x (pM n) ^ 2 = (∑ j, x j ^ 2) - ((n : ℝ) + 1)⁻¹ := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, pM, sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hx, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem solution {n : ℕ} (hn : 1 ≤ n) :
    dist (pM n) (facetPt n) ^ 2 = 1 / ((n : ℝ) * ((n : ℝ) + 1)) ∧
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∑ j, x j = 1} ∩
          Metric.closedBall (pM n) (dist (pM n) (facetPt n)) ⊆ modelS n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hf : ∑ j, facetPt n j = 1 := by
    simp [Fin.sum_univ_succ, facetPt, hn'.ne']
  have hf₂ : ∑ j, facetPt n j ^ 2 = (n : ℝ)⁻¹ := by
    simp [Fin.sum_univ_succ, facetPt]
    field_simp
  have hr : dist (pM n) (facetPt n) ^ 2 = (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
    rw [dist_comm, dist_sq_to_centroid _ hf, hf₂]
  constructor
  · rw [hr]
    field_simp
    ring
  rintro x ⟨hx, hball⟩
  change ∑ j, x j = 1 at hx
  have hdist := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hball) 2
  rw [dist_sq_to_centroid _ hx, hr, sub_le_sub_iff_right] at hdist
  have hbound : (n : ℝ) * ∑ j, x j ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdist hn'.le).trans_eq (mul_inv_cancel₀ hn'.ne')
  have hpos (i : Fin (n + 1)) : 0 ≤ x i := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => x j)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hx,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hcs
    nlinarith [mul_nonneg hn'.le (sq_nonneg (x i))]
  have hexp : (∑ i, x i • EuclideanSpace.single i (1 : ℝ)) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr x
  rw [← hexp]
  exact (convex_convexHull _ _).sum_mem (fun i _ => hpos i) hx
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
