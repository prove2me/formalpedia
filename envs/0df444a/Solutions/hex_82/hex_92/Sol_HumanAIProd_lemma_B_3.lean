-- Prove2me | solution 1 for HumanAIProd.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:55.402796+00:00
-- url     : https://prove2.me/submissions/134f3779-3ad0-4592-be82-b0e6f32d324b

import Mathlib
import Mathlib

open Set Filter

private lemma ratio {N k : ℕ} {X Y : ℕ → ℝ} (hk : k ≤ N)
    (hx : 0 < ∑ i ∈ Finset.Icc 1 N, X i) (hy : 0 < ∑ i ∈ Finset.Icc 1 N, Y i)
    (h : ∀ i j, 1 ≤ i → i ≤ k → k < j → j ≤ N → X i * Y j ≤ Y i * X j) :
    (∑ i ∈ Finset.Icc 1 k, X i) / (∑ i ∈ Finset.Icc 1 N, X i) ≤
    (∑ i ∈ Finset.Icc 1 k, Y i) / (∑ i ∈ Finset.Icc 1 N, Y i) := by
  let S := Finset.Icc 1 k
  let T := Finset.Icc 1 N
  have sub : S ⊆ T := fun i hi => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hk⟩
  have aux : (∑ i ∈ S, X i) * (∑ j ∈ T \ S, Y j) ≤ (∑ i ∈ S, Y i) * (∑ j ∈ T \ S, X j) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [S,T,Finset.mem_sdiff, Finset.mem_Icc] at hi hj
    exact h i j hi.1 hi.2 (by omega) hj.1.2
  apply (div_le_div_iff₀ hx hy).2
  rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub]
  dsimp [S,T] at aux
  linarith only [aux]

private lemma productCross {x y : ℕ → ℝ} {S T : Finset ℕ} (hs : S ⊆ T)
    (h : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ x i) :
    (∏ i ∈ S, x i) * (∏ j ∈ T, y j) ≤ (∏ i ∈ S, y i) * (∏ j ∈ T, x j) := by
  have px := Finset.prod_nonneg (s := S) (f := x) fun i hi => (h i (hs hi)).1.trans (h i (hs hi)).2
  have py := Finset.prod_nonneg (s := S) (f := y) fun i hi => (h i (hs hi)).1
  have hle : (∏ i ∈ T \ S, y i) ≤ ∏ i ∈ T \ S, x i :=
    Finset.prod_le_prod (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).1)
      (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).2)
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg px py)]

theorem solution (N : ℕ) (x y : ℕ → ℝ)
    (hxy : ∀ i ∈ Finset.Icc 1 N, 0 ≤ y i ∧ y i ≤ x i)
    (hx : 0 < ∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, x i)
    (hy : 0 < ∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, y i)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
    (∑ m ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc 1 m, x i) /
        (∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, x i) ≤
      (∑ m ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc 1 m, y i) /
        (∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, y i) := by
  apply ratio (Finset.mem_Icc.mp hk).2 hx hy
  intro i j hi hik hkj hj
  apply productCross
  · intro t ht
    simp only [Finset.mem_Icc] at *
    omega
  · intro t ht
    exact hxy t (by simp only [Finset.mem_Icc] at *; omega)
