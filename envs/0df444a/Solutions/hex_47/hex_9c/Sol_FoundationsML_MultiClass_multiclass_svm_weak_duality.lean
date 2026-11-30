-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:36:59.991389+00:00
-- url     : https://prove2.me/submissions/dcad80cb-4cec-4d89-afa0-b2b3ffc76caf

import Mathlib

theorem solution {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0) :
    ∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j)) ≤
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i := by
  set v : Fin k → E := fun l => ∑ i, a i l • Φ (x i) with hv
  have hK : ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j)) = ∑ l, ‖v l‖ ^ 2 := by
    have : ∀ l, ‖v l‖ ^ 2 = ∑ i, ∑ j, a i l * a j l * inner ℝ (Φ (x i)) (Φ (x j)) := by
      intro l
      rw [← real_inner_self_eq_norm_sq, hv]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]; ring
    simp only [this, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have hwv : ∀ l, inner ℝ (W l) (v l) - (1 / 2) * ‖v l‖ ^ 2 ≤ (1 / 2) * ‖W l‖ ^ 2 := by
    intro l
    have := norm_sub_sq_real (W l) (v l)
    nlinarith [sq_nonneg ‖W l - v l‖]
  have hlin : ∑ l, inner ℝ (W l) (v l) = ∑ i, ∑ l, a i l * inner ℝ (W l) (Φ (x i)) := by
    simp only [hv, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
  have hrow : ∀ i, a i (y i) * (1 - ξ i) ≤ ∑ l, a i l * inner ℝ (W l) (Φ (x i)) := by
    intro i
    set s := inner ℝ (W (y i)) (Φ (x i))
    have hsplit : ∑ l, a i l * inner ℝ (W l) (Φ (x i)) =
        a i (y i) * s + ∑ l ∈ Finset.univ.erase (y i), a i l * inner ℝ (W l) (Φ (x i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))]
    have hsum : ∑ l ∈ Finset.univ.erase (y i), a i l = - a i (y i) := by
      have := ha3 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))] at this
      linarith
    have hle : ∑ l ∈ Finset.univ.erase (y i), a i l * (s - 1 + ξ i) ≤
        ∑ l ∈ Finset.univ.erase (y i), a i l * inner ℝ (W l) (Φ (x i)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hne := Finset.ne_of_mem_erase hl
      have h1 := ha2 i l hne
      have h2 := hfeas i l hne
      nlinarith
    rw [← Finset.sum_mul, hsum] at hle
    rw [hsplit]
    nlinarith
  have hmain : ∑ i, a i (y i) * (1 - ξ i) - (1 / 2) * ∑ l, ‖v l‖ ^ 2 ≤ (1 / 2) * ∑ l, ‖W l‖ ^ 2 := by
    have h1 : ∑ i, a i (y i) * (1 - ξ i) ≤ ∑ l, inner ℝ (W l) (v l) := by
      rw [hlin]; exact Finset.sum_le_sum fun i _ => hrow i
    have h2 : ∑ l, (inner ℝ (W l) (v l) - (1 / 2) * ‖v l‖ ^ 2) ≤ ∑ l, (1 / 2) * ‖W l‖ ^ 2 :=
      Finset.sum_le_sum fun l _ => hwv l
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  have hslack : ∑ i, a i (y i) - ∑ i, a i (y i) * (1 - ξ i) ≤ C * ∑ i, ξ i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := ha1 i
    nlinarith [hξ i]
  rw [hK]
  linarith
