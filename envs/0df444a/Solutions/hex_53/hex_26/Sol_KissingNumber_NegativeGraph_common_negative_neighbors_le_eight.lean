-- Prove2me | solution 1 for KissingNumber.NegativeGraph.common_negative_neighbors_le_eight
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-15T09:49:40.673391+00:00
-- url     : https://prove2.me/submissions/9c9a10ef-4c96-4652-b53d-57238fec4e42

import Definitions.hex_77.hex_0a.Def_KissingNumber
import Theorems.hex_4e.hex_32.Thm_KissingNumber_NegativeGraph_common_negative_neighbors_project
open scoped InnerProductSpace BigOperators
namespace KissingNumber.NegativeGraph

private lemma gram_sum {N : ℕ} {ι : Type} [Fintype ι]
    (v : Fin N → ι → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, v i k * v j k := by
  have h : (∑ i, ∑ j, ∑ k, v i k * v j k) = ∑ k, (∑ i, v i k)^2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => ∑ k, v p.1 k * v p.2 k)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A cubic polynomial bound for real three-dimensional spherical codes. -/
theorem three_dimensional_quarter_bound {N : ℕ} (y : Fin N → Ambient 3)
    (hy : ∀ i, ‖y i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ ≤ 1/4) : N ≤ 8 := by
  classical
  let g (i j : Fin N) := ⟪y i,y j⟫_ℝ
  have diag (i : Fin N) : g i i = 1 := by
    simp [g, real_inner_self_eq_norm_sq, hy]
  have coords (i j : Fin N) : g i j = ∑ k, y i k * y j k := by
    unfold g
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have linear : 0 ≤ ∑ i, ∑ j, g i j := by
    simp_rw [coords]
    exact gram_sum (fun i k => y i k)
  let A (i : Fin N) (p : Fin 3 × Fin 3) :=
    y i p.1 * y i p.2 - (if p.1 = p.2 then (1:ℝ)/3 else 0)
  have quad (i j : Fin N) : (∑ p, A i p * A j p) = g i j ^ 2 - 1/3 := by
    have h (l : Fin N) : ∑ k, y l k * y l k = 1 := (coords l l).symm.trans (diag l)
    rw [Fintype.sum_prod_type, coords, sq, Finset.sum_mul_sum]
    simp only [A, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have rearr (k l : Fin 3) :
        y i k * y i l * (y j k * y j l) = y i k * y j k * (y i l * y j l) := by ring
    simp only [rearr, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_mul, ← Finset.mul_sum, h]
    ring
  have quadratic : 0 ≤ ∑ i, ∑ j, (g i j ^ 2 - 1/3) := by
    simp_rw [← quad]
    exact gram_sum A
  let B (i : Fin N) (p : Fin 3 × Fin 3 × Fin 3) := y i p.1 * y i p.2.1 * y i p.2.2
  have cube (i j : Fin N) : (∑ p, B i p * B j p) = g i j ^ 3 := by
    rw [coords, pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type, Finset.sum_mul, B]
    iterate 3 (apply Finset.sum_congr rfl; intro _ _)
    ring
  have cubic : 0 ≤ ∑ i, ∑ j, g i j ^ 3 := by
    simp_rw [← cube]
    exact gram_sum B
  have point (i j : Fin N) :
      g i j ^ 3 + 19/20 * (g i j ^ 2 - 1/3) + 3/50 * g i j + 17/75 ≤
        if i = j then (48:ℝ)/25 else 0 := by
    by_cases hij : i = j
    · subst j
      norm_num [diag]
    rw [if_neg hij]
    have h : g i j ≤ 1/4 := hsep i j hij
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g i j + 3/5))
      (sub_nonpos.mpr h)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  by_contra! large
  have hn : (9:ℝ) ≤ N := by exact_mod_cast (show 9 ≤ N by omega)
  nlinarith only [total, linear, quadratic, cubic, hn]

end KissingNumber.NegativeGraph

theorem solution {N : ℕ}
    (p q : KissingNumber.Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2)
    (x : Fin N → KissingNumber.Ambient 5)
    (hxNorm : ∀ i, ‖x i‖ = 1)
    (hxSep : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/2)
    (hx : ∀ i, ⟪x i,p⟫_ℝ < -1/2 ∧ ⟪x i,q⟫_ℝ < -1/2) : N ≤ 8 := by
  by_cases hN : 2 ≤ N
  · obtain ⟨y, hy, hs⟩ := KissingNumber.NegativeGraph.common_negative_neighbors_project hN p q hp hq hlo hhi x hxNorm hxSep hx
    exact KissingNumber.NegativeGraph.three_dimensional_quarter_bound y hy hs
  omega

#print axioms solution
