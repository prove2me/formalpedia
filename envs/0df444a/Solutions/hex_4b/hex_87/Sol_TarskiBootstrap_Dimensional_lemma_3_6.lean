-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:56:08.823543+00:00
-- url     : https://prove2.me/submissions/5d8bc643-b7db-4116-a213-c7f2d5882ed8

import Mathlib

open scoped Matrix RealInnerProductSpace

open scoped Classical

lemma TBB6_symm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ n) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

lemma TBB6_rowsum (m : ℕ) (a : ℕ → ℝ) (hpos : ∀ i, 0 < a i) (hs : Summable a) (i : Fin m) :
    ∑ j : Fin m, a (Nat.dist i.val j.val) ≤ a 0 + 2 * ∑' k : ℕ, a (k + 1) := by
  have hs1 : Summable (fun k => a (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have htsum : ∑' k, a k = a 0 + ∑' k : ℕ, a (k + 1) := hs.tsum_eq_zero_add
  set L := Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)
  set R := Finset.univ.filter (fun j : Fin m => ¬ j.val ≤ i.val)
  have hsplit : ∑ j : Fin m, a (Nat.dist i.val j.val) =
      ∑ j ∈ L, a (Nat.dist i.val j.val) + ∑ j ∈ R, a (Nat.dist i.val j.val) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hL : ∑ j ∈ L, a (Nat.dist i.val j.val) ≤ ∑' k, a k := by
    have : ∑ j ∈ L, a (Nat.dist i.val j.val) =
        ∑ d ∈ L.image (fun j : Fin m => i.val - j.val), a d := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        congr 1
        unfold Nat.dist; omega
      · intro j hj j' hj' h
        simp only [L, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
        simp only at h
        exact Fin.ext (by omega)
    rw [this]
    exact Summable.sum_le_tsum _ (fun k _ => (hpos k).le) hs
  have hR : ∑ j ∈ R, a (Nat.dist i.val j.val) ≤ ∑' k : ℕ, a (k + 1) := by
    have : ∑ j ∈ R, a (Nat.dist i.val j.val) =
        ∑ d ∈ R.image (fun j : Fin m => j.val - i.val - 1), a (d + 1) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        congr 1
        unfold Nat.dist; omega
      · intro j hj j' hj' h
        simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
        simp only at h
        exact Fin.ext (by omega)
    rw [this]
    exact Summable.sum_le_tsum _ (fun k _ => (hpos _).le) hs1
  rw [hsplit]
  linarith

theorem solution (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i, (A i).IsSymm) (hidem : ∀ i, A i * A i = A i)
    (a : ℕ → ℝ) (hpositive : ∀ i, 0 < a i) (hsummable : Summable a)
    (hoverlap : ∀ i j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * A j)‖ ≤ a (Nat.dist i.val j.val)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, A i)‖ ≤ a 0 + 2 * ∑' i : ℕ, a (i + 1) := by
  set S := a 0 + 2 * ∑' i : ℕ, a (i + 1)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ ∑' i : ℕ, a (i + 1) := tsum_nonneg (fun i => (hpositive _).le)
    have := hpositive 0
    simp only [S]; linarith
  set T : Fin m → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun i => Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)
  have hTi : ∀ i z, T i (T i z) = T i z := by
    intro i z
    have : Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * A i) = T i * T i := map_mul _ _ _
    rw [hidem i] at this
    exact (congrArg (fun L => L z) this).symm
  have hTs : ∀ i x y, ⟪T i x, y⟫ = ⟪x, T i y⟫ := fun i x y => TBB6_symm (A i) (hsymm i) x y
  have hTij : ∀ i j, ‖T i * T j‖ ≤ a (Nat.dist i.val j.val) := by
    intro i j
    have : Matrix.toEuclideanCLM (𝕜 := ℝ) (A i * A j) = T i * T j := map_mul _ _ _
    rw [← this]; exact hoverlap i j
  have hB : Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, A i) = ∑ i, T i := map_sum _ _ _
  rw [hB]
  refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun z => ?_
  set w := (∑ i, T i) z with hw
  have hwsum : w = ∑ i, T i z := by
    simp only [hw, ContinuousLinearMap.sum_apply]
  set x : Fin m → ℝ := fun i => ‖T i z‖
  have hx0 : ∀ i, 0 ≤ x i := fun i => norm_nonneg _
  -- ‖w‖² ≤ S Σ x_i²
  have hpair : ∀ i j, ⟪T i z, T j z⟫ ≤ a (Nat.dist i.val j.val) * ((x i ^ 2 + x j ^ 2) / 2) := by
    intro i j
    have h1 : ⟪T i z, T j z⟫ = ⟪T i z, (T i * T j) (T j z)⟫ := by
      conv_lhs => rw [← hTi i z, ← hTi j z]
      rw [hTs i]
      rfl
    rw [h1]
    have h2 := real_inner_le_norm (T i z) ((T i * T j) (T j z))
    have h3 : ‖(T i * T j) (T j z)‖ ≤ ‖T i * T j‖ * ‖T j z‖ := (T i * T j).le_opNorm _
    have h4 := hTij i j
    have hapos := (hpositive (Nat.dist i.val j.val)).le
    have h5 : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by nlinarith [sq_nonneg (x i - x j)]
    calc ⟪T i z, (T i * T j) (T j z)⟫ ≤ x i * (‖T i * T j‖ * x j) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (hx0 i))
      _ ≤ x i * (a (Nat.dist i.val j.val) * x j) := by
          apply mul_le_mul_of_nonneg_left _ (hx0 i)
          exact mul_le_mul_of_nonneg_right h4 (hx0 j)
      _ = a (Nat.dist i.val j.val) * (x i * x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hapos
  have hw2 : ‖w‖ ^ 2 = ∑ i, ∑ j, ⟪T i z, T j z⟫ := by
    rw [← real_inner_self_eq_norm_sq, hwsum, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_sum]
  have hsym_sum : ∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * ((x i ^ 2 + x j ^ 2) / 2) =
      ∑ i : Fin m, x i ^ 2 * ∑ j : Fin m, a (Nat.dist i.val j.val) := by
    have e1 : ∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * ((x i ^ 2 + x j ^ 2) / 2) =
        (∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * x i ^ 2) / 2 +
        (∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * x j ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      ring
    have e2 : ∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * x j ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * x i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Nat.dist_comm]
    rw [e1, e2]
    rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero)]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hrow : ∑ i : Fin m, x i ^ 2 * ∑ j : Fin m, a (Nat.dist i.val j.val) ≤ S * ∑ i : Fin m, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [mul_comm S]
    exact mul_le_mul_of_nonneg_left (TBB6_rowsum m a hpositive hsummable i) (sq_nonneg _)
  have hxsq : ∑ i, x i ^ 2 = ⟪z, w⟫ := by
    rw [hwsum, inner_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [x]
    rw [← real_inner_self_eq_norm_sq, hTs i, hTi i z]
  have hzw : ⟪z, w⟫ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
  have hmain : ‖w‖ ^ 2 ≤ S * (‖z‖ * ‖w‖) := by
    calc ‖w‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ⟪T i z, T j z⟫ := hw2
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, a (Nat.dist i.val j.val) * ((x i ^ 2 + x j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = ∑ i : Fin m, x i ^ 2 * ∑ j : Fin m, a (Nat.dist i.val j.val) := hsym_sum
      _ ≤ S * ∑ i : Fin m, x i ^ 2 := hrow
      _ = S * ⟪z, w⟫ := by rw [hxsq]
      _ ≤ S * (‖z‖ * ‖w‖) := mul_le_mul_of_nonneg_left hzw hS0
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖w‖ * ‖w‖ ≤ (S * ‖z‖) * ‖w‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos
