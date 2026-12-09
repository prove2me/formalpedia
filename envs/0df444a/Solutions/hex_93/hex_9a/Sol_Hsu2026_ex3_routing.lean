-- Prove2me | solution 1 for Hsu2026.ex3_routing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:32:10.666274+00:00
-- url     : https://prove2.me/submissions/7072d4bc-5ed8-41b9-9f00-c7680507c072

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma ex3_prod (u v : ℝ) : ex3Mat u * ex3Mat v =
      !![9 / 10, v / 10, (1 - v) / 10;
         9 / 100, 9 / 10 + (1 - u + u * v) / 100, u * (1 - v) / 100;
         9 / 100, 9 / 10 + v / 100, (1 - v) / 100] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma ex3_row_good (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (i : Fin 3) : (∀ j, 0 ≤ (ex3Mat u * ex3Mat v) i j) ∧ 9 / 100 ≤ (ex3Mat u * ex3Mat v) i 0 := by
  rw [ex3_prod]
  constructor
  · intro j
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith
  · fin_cases i <;> simp <;> norm_num

lemma overlap_ge (p q : Fin 3 → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (c : ℝ) (h0 : c ≤ p 0) (h1 : c ≤ q 0) : c ≤ overlap p q := by
  unfold overlap
  rw [Fin.sum_univ_three]
  have := le_min (hp 1) (hq 1)
  have := le_min (hp 2) (hq 2)
  have := le_min h0 h1
  linarith

lemma ex3_stoch (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsStochastic (ex3Mat u) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex3Mat] <;> linarith
  · fin_cases i <;> simp [ex3Mat, Fin.sum_univ_three] <;> ring

lemma phi_range (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) :
    0 ≤ μ 2 * (1 - μ 1) ∧ μ 2 * (1 - μ 1) ≤ 1 := by
  obtain ⟨hnn, hs⟩ := hμ
  simp only [Fin.sum_univ_three] at hs
  have := hnn 0; have := hnn 1; have := hnn 2
  constructor <;> nlinarith

lemma T_prob (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) : IsProbRow (chainMap ex3Chain μ) := by
  have hr := phi_range μ hμ
  obtain ⟨hnn, hs⟩ := hμ
  have hst := ex3_stoch _ hr.1 hr.2
  refine ⟨fun j => ?_, ?_⟩
  · unfold chainMap ex3Chain
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hnn i) (hst.1 i j)
  · unfold chainMap ex3Chain
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hst.2, mul_one, hs]

lemma prodSeq_two (μ : Fin 3 → ℝ) :
    prodSeq ex3Chain 2 μ = ex3Chain μ * ex3Chain (chainMap ex3Chain μ) := by
  simp [prodSeq, List.ofFn_succ]

lemma ex3_row_good' (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) (i : Fin 3) :
    (∀ j, 0 ≤ prodSeq ex3Chain 2 μ i j) ∧ 9 / 100 ≤ prodSeq ex3Chain 2 μ i 0 := by
  rw [prodSeq_two]
  have h1 := phi_range μ hμ
  have h2 := phi_range _ (T_prob μ hμ)
  exact ex3_row_good _ _ h1.1 h1.2 h2.1 h2.2 i

theorem solution :
    (∀ u v : ℝ, ex3Mat u * ex3Mat v =
      !![9 / 10, v / 10, (1 - v) / 10;
         9 / 100, 9 / 10 + (1 - u + u * v) / 100, u * (1 - v) / 100;
         9 / 100, 9 / 10 + v / 100, (1 - v) / 100]) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsStochastic (ex3Mat u)) ∧
    overlap ((ex3Mat 0 * ex3Mat 0) 0) ((ex3Mat 0 * ex3Mat 0) 1) = 9 / 100 ∧
    overlap (ex3Mat 0 0) (ex3Mat 0 1) = 0 ∧
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      9 / 100 ≤ overlap (prodSeq ex3Chain 2 μ i) (prodSeq ex3Chain 2 ν j)) := by
  refine ⟨ex3_prod, ex3_stoch, ?_, ?_, ?_⟩
  · rw [ex3_prod]; simp [overlap, Fin.sum_univ_three]; norm_num
  · simp [overlap, ex3Mat, Fin.sum_univ_three]; norm_num
  · intro μ ν hμ hν i j
    obtain ⟨a1, a2⟩ := ex3_row_good' μ hμ i
    obtain ⟨b1, b2⟩ := ex3_row_good' ν hν j
    exact overlap_ge _ _ a1 b1 _ a2 b2
