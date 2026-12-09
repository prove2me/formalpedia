-- Prove2me | solution 1 for Hsu2026.ex2_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:01:45.618132+00:00
-- url     : https://prove2.me/submissions/38290c8e-079e-4cb4-9cae-fd5181d97278

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

noncomputable def M2 (a : Fin 4 → ℝ) : Mat 4 :=
  !![1 / 2 - a 0, 1 / 2, a 0, 0;
     0, 1 / 2 - a 1, 1 / 2, a 1;
     a 2, 0, 1 / 2 - a 2, 1 / 2;
     1 / 2, a 3, 0, 1 / 2 - a 3]

noncomputable def aV (γ : ℝ) (μ : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => γ * max (μ i - μ (i + 2)) 0

lemma M2_eq (γ : ℝ) (μ : Fin 4 → ℝ) : ex2Chain γ μ = M2 (aV γ μ) := rfl

lemma M2_row (a a' : Fin 4 → ℝ) (i : Fin 4) :
    l1norm (M2 a i - M2 a' i) = 2 * |a i - a' i| := by
  fin_cases i <;> simp [M2, l1norm, Fin.sum_univ_four]
  all_goals (rw [abs_sub_comm (a' _) (a _)]; ring)

lemma M2_stoch (γ : ℝ) (h1 : γ < 1 / 2) (a : Fin 4 → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ γ) : IsStochastic (M2 a) := by
  have := ha0 0; have := ha0 1; have := ha0 2; have := ha0 3
  have := ha1 0; have := ha1 1; have := ha1 2; have := ha1 3
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [M2] <;> linarith
  · fin_cases i <;> simp [M2, Fin.sum_univ_four] <;> ring

lemma aV_range (γ : ℝ) (h0 : 0 < γ) (μ : Fin 4 → ℝ) (hμ : IsProbRow μ) (i : Fin 4) :
    0 ≤ aV γ μ i ∧ aV γ μ i ≤ γ := by
  have hs := hμ.2
  simp only [Fin.sum_univ_four] at hs
  have := hμ.1 0; have := hμ.1 1; have := hμ.1 2; have := hμ.1 3
  have hle : max (μ i - μ (i + 2)) 0 ≤ 1 := by
    apply max_le _ zero_le_one
    have := hμ.1 (i + 2)
    fin_cases i <;> simp <;> linarith
  refine ⟨mul_nonneg h0.le (le_max_right _ _), ?_⟩
  unfold aV
  nlinarith [le_max_right (μ i - μ (i + 2)) 0]

lemma aV_lip (γ : ℝ) (h0 : 0 < γ) (μ ν : Fin 4 → ℝ) (i : Fin 4) :
    |aV γ μ i - aV γ ν i| ≤ γ * l1norm (μ - ν) := by
  unfold aV
  rw [← mul_sub, abs_mul, abs_of_pos h0]
  apply mul_le_mul_of_nonneg_left _ h0.le
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : μ i - μ (i + 2) - (ν i - ν (i + 2)) = (μ i - ν i) - (μ (i + 2) - ν (i + 2)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  simp only [l1norm, Fin.sum_univ_four, Pi.sub_apply]
  have := abs_nonneg (μ 0 - ν 0); have := abs_nonneg (μ 1 - ν 1)
  have := abs_nonneg (μ 2 - ν 2); have := abs_nonneg (μ 3 - ν 3)
  fin_cases i <;> simp <;> linarith

lemma prod_row_sens {n : ℕ} (A A' B B' : Mat n) (hA' : IsStochastic A') (hB : IsStochastic B)
    (β : ℝ) (hβ : ∀ k, l1norm (B k - B' k) ≤ β) (i : Fin n) :
    l1norm ((A * B) i - (A' * B') i) ≤ l1norm (A i - A' i) + β := by
  unfold l1norm
  have e : ∀ l, ((A * B) i - (A' * B') i) l =
      ∑ k, (A i k - A' i k) * B k l + ∑ k, A' i k * (B k l - B' k l) := by
    intro l
    simp only [Pi.sub_apply, Matrix.mul_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  simp_rw [e]
  calc ∑ l, |∑ k, (A i k - A' i k) * B k l + ∑ k, A' i k * (B k l - B' k l)|
      ≤ ∑ l, (∑ k, |A i k - A' i k| * B k l + ∑ k, A' i k * |B k l - B' k l|) := by
        apply Finset.sum_le_sum; intro l _
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (hB.1 k l)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (hA'.1 i k)]
    _ = ∑ k, |A i k - A' i k| + ∑ k, A' i k * ∑ l, |(B k - B' k) l| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun l k => A' i k * _)]
        congr 1
        · apply Finset.sum_congr rfl; intro k _
          rw [← Finset.mul_sum, hB.2 k, mul_one]
        · apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]; rfl
    _ ≤ ∑ k, |A i k - A' i k| + ∑ k, A' i k * β := by
        gcongr with k _
        · exact hA'.1 i k
        · exact hβ k
    _ = ∑ k, |(A i - A' i) k| + β := by
        rw [← Finset.sum_mul, hA'.2 i, one_mul]; rfl

lemma vec_sens {n : ℕ} (μ ν : Fin n → ℝ) (hν : IsProbRow ν) (A A' : Mat n) (hA : IsStochastic A)
    (β : ℝ) (hβ : ∀ k, l1norm (A k - A' k) ≤ β) :
    l1norm (Matrix.vecMul μ A - Matrix.vecMul ν A') ≤ l1norm (μ - ν) + β := by
  unfold l1norm
  have e : ∀ l, (Matrix.vecMul μ A - Matrix.vecMul ν A') l =
      ∑ k, (μ k - ν k) * A k l + ∑ k, ν k * (A k l - A' k l) := by
    intro l
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  simp_rw [e]
  calc ∑ l, |∑ k, (μ k - ν k) * A k l + ∑ k, ν k * (A k l - A' k l)|
      ≤ ∑ l, (∑ k, |μ k - ν k| * A k l + ∑ k, ν k * |A k l - A' k l|) := by
        apply Finset.sum_le_sum; intro l _
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (hA.1 k l)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (hν.1 k)]
    _ = ∑ k, |μ k - ν k| + ∑ k, ν k * ∑ l, |(A k - A' k) l| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun l k => ν k * _)]
        congr 1
        · apply Finset.sum_congr rfl; intro k _
          rw [← Finset.mul_sum, hA.2 k, mul_one]
        · apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]; rfl
    _ ≤ ∑ k, |μ k - ν k| + ∑ k, ν k * β := by
        gcongr with k _
        · exact hν.1 k
        · exact hβ k
    _ = ∑ k, |(μ - ν) k| + β := by
        rw [← Finset.sum_mul, hν.2, one_mul]; rfl

lemma T2_prob (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1 / 2) (μ : Fin 4 → ℝ) (hμ : IsProbRow μ) :
    IsProbRow (chainMap (ex2Chain γ) μ) := by
  have hst := M2_stoch γ h1 _ (fun i => (aV_range γ h0 μ hμ i).1) (fun i => (aV_range γ h0 μ hμ i).2)
  rw [← M2_eq] at hst
  refine ⟨fun j => ?_, ?_⟩
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hst.1 i j)
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hst.2, mul_one, hμ.2]

lemma prodSeq2 (γ : ℝ) (μ : Fin 4 → ℝ) :
    prodSeq (ex2Chain γ) 2 μ = ex2Chain γ μ * ex2Chain γ (chainMap (ex2Chain γ) μ) := by
  simp [prodSeq, List.ofFn_succ]

noncomputable def Lb (γ : ℝ) : Mat 4 :=
  !![(1 / 2 - γ) ^ 2, 1 / 2 - γ, 1 / 4, 0;
     0, (1 / 2 - γ) ^ 2, 1 / 2 - γ, 1 / 4;
     1 / 4, 0, (1 / 2 - γ) ^ 2, 1 / 2 - γ;
     1 / 2 - γ, 1 / 4, 0, (1 / 2 - γ) ^ 2]

set_option maxHeartbeats 2000000 in
lemma Lb_le (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1 / 2) (a b : Fin 4 → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ γ) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ γ) (i k : Fin 4) :
    Lb γ i k ≤ (M2 a * M2 b) i k := by
  have := ha0 0; have := ha0 1; have := ha0 2; have := ha0 3
  have := ha1 0; have := ha1 1; have := ha1 2; have := ha1 3
  have := hb0 0; have := hb0 1; have := hb0 2; have := hb0 3
  have := hb1 0; have := hb1 1; have := hb1 2; have := hb1 3
  fin_cases i <;> fin_cases k <;> simp [Lb, M2, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith [mul_nonneg (ha0 0) (hb0 0), mul_nonneg (ha0 1) (hb0 1), mul_nonneg (ha0 2) (hb0 2),
      mul_nonneg (ha0 3) (hb0 3), mul_nonneg (ha0 0) (hb0 2), mul_nonneg (ha0 1) (hb0 3),
      mul_nonneg (ha0 2) (hb0 0), mul_nonneg (ha0 3) (hb0 1),
      mul_le_mul (show 1 / 2 - γ ≤ 1 / 2 - a 0 by linarith) (show 1 / 2 - γ ≤ 1 / 2 - b 0 by linarith)
        (by linarith) (by linarith),
      mul_le_mul (show 1 / 2 - γ ≤ 1 / 2 - a 1 by linarith) (show 1 / 2 - γ ≤ 1 / 2 - b 1 by linarith)
        (by linarith) (by linarith),
      mul_le_mul (show 1 / 2 - γ ≤ 1 / 2 - a 2 by linarith) (show 1 / 2 - γ ≤ 1 / 2 - b 2 by linarith)
        (by linarith) (by linarith),
      mul_le_mul (show 1 / 2 - γ ≤ 1 / 2 - a 3 by linarith) (show 1 / 2 - γ ≤ 1 / 2 - b 3 by linarith)
        (by linarith) (by linarith),
      mul_nonneg (show 0 ≤ 1 / 2 - a 0 by linarith) (hb0 0),
      mul_nonneg (show 0 ≤ 1 / 2 - a 1 by linarith) (hb0 1),
      mul_nonneg (show 0 ≤ 1 / 2 - a 2 by linarith) (hb0 2),
      mul_nonneg (show 0 ≤ 1 / 2 - a 3 by linarith) (hb0 3),
      mul_nonneg (ha0 0) (show 0 ≤ 1 / 2 - b 2 by linarith),
      mul_nonneg (ha0 1) (show 0 ≤ 1 / 2 - b 3 by linarith),
      mul_nonneg (ha0 2) (show 0 ≤ 1 / 2 - b 0 by linarith),
      mul_nonneg (ha0 3) (show 0 ≤ 1 / 2 - b 1 by linarith)]

set_option maxHeartbeats 2000000 in
lemma Lb_overlap (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1 / 2) (i j : Fin 4) :
    2 * (1 / 2 - γ) ^ 2 ≤ ∑ k, min (Lb γ i k) (Lb γ j k) := by
  have c0 : 0 ≤ (1 / 2 - γ) ^ 2 := sq_nonneg _
  have c01 : (1 / 2 - γ) ^ 2 ≤ 1 / 2 - γ := by nlinarith
  have c02 : (1 / 2 - γ) ^ 2 ≤ 1 / 4 := by nlinarith
  have c1 : 0 ≤ 1 / 2 - γ := by linarith
  fin_cases i <;> fin_cases j <;> simp [Lb, Fin.sum_univ_four] <;>
    (try simp only [min_def]) <;> (try split_ifs) <;> linarith

theorem solution (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1 / 2) :
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      2 * (1 / 2 - γ) ^ 2 ≤ overlap (prodSeq (ex2Chain γ) 2 μ i) (prodSeq (ex2Chain γ) 2 ν j)) ∧
    ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq (ex2Chain γ) 2 μ) (prodSeq (ex2Chain γ) 2 ν) ≤
        (4 * γ + 4 * γ ^ 2) * l1norm (μ - ν) := by
  constructor
  · intro μ ν hμ hν i j
    rw [prodSeq2, prodSeq2, M2_eq, M2_eq, M2_eq, M2_eq]
    have hTμ := T2_prob γ h0 h1 μ hμ
    have hTν := T2_prob γ h0 h1 ν hν
    refine (Lb_overlap γ h0 h1 i j).trans ?_
    unfold overlap
    apply Finset.sum_le_sum; intro k _
    apply min_le_min
    · exact Lb_le γ h0 h1 _ _ (fun i => (aV_range γ h0 μ hμ i).1) (fun i => (aV_range γ h0 μ hμ i).2)
        (fun i => (aV_range γ h0 _ hTμ i).1) (fun i => (aV_range γ h0 _ hTμ i).2) i k
    · exact Lb_le γ h0 h1 _ _ (fun i => (aV_range γ h0 ν hν i).1) (fun i => (aV_range γ h0 ν hν i).2)
        (fun i => (aV_range γ h0 _ hTν i).1) (fun i => (aV_range γ h0 _ hTν i).2) j k
  · intro μ ν hμ hν
    set δ := l1norm (μ - ν) with hδ
    have hTμ := T2_prob γ h0 h1 μ hμ
    have hTν := T2_prob γ h0 h1 ν hν
    have hstμ := M2_stoch γ h1 _ (fun i => (aV_range γ h0 μ hμ i).1) (fun i => (aV_range γ h0 μ hμ i).2)
    have hstν := M2_stoch γ h1 _ (fun i => (aV_range γ h0 ν hν i).1) (fun i => (aV_range γ h0 ν hν i).2)
    have hstTμ := M2_stoch γ h1 _ (fun i => (aV_range γ h0 _ hTμ i).1)
      (fun i => (aV_range γ h0 _ hTμ i).2)
    have hrow1 : ∀ k, l1norm (M2 (aV γ μ) k - M2 (aV γ ν) k) ≤ 2 * γ * δ := by
      intro k; rw [M2_row]
      have := aV_lip γ h0 μ ν k; linarith
    have hT : l1norm (chainMap (ex2Chain γ) μ - chainMap (ex2Chain γ) ν) ≤ δ + 2 * γ * δ := by
      unfold chainMap
      rw [M2_eq, M2_eq]
      exact vec_sens μ ν hν _ _ hstμ _ hrow1
    have hrow2 : ∀ k, l1norm (M2 (aV γ (chainMap (ex2Chain γ) μ)) k -
        M2 (aV γ (chainMap (ex2Chain γ) ν)) k) ≤ 2 * γ * (δ + 2 * γ * δ) := by
      intro k; rw [M2_row]
      have := aV_lip γ h0 (chainMap (ex2Chain γ) μ) (chainMap (ex2Chain γ) ν) k
      have := mul_le_mul_of_nonneg_left hT h0.le
      linarith
    rw [prodSeq2, prodSeq2, M2_eq, M2_eq, M2_eq, M2_eq]
    unfold rowDist
    apply ciSup_le
    intro i
    refine (prod_row_sens _ _ _ _ hstν hstTμ _ hrow2 i).trans ?_
    have := hrow1 i
    nlinarith
