-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_kkt_optimality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:59:07.858819+00:00
-- url     : https://prove2.me/submissions/6884ecdf-16fe-4476-bc3f-c81413ac7d35

import Theorems.hex_47.hex_9c.Thm_FoundationsML_MultiClass_multiclass_svm_weak_duality

open FoundationsML.MultiClass

theorem solution {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0)
    (hW : ∀ l, W l = ∑ i, a i l • Φ (x i))
    (hcs1 : ∀ i, ∀ l, l ≠ y i → a i l *
      (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)) - 1 + ξ i) = 0)
    (hcs2 : ∀ i, ξ i * (C - a i (y i)) = 0) :
    (∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j)) =
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i) ∧
    (∀ (W' : Fin k → E) (ξ' : Fin m → ℝ), (∀ i, 0 ≤ ξ' i) →
      (∀ i, ∀ l, l ≠ y i → inner ℝ (W' l) (Φ (x i)) + 1 - ξ' i ≤ inner ℝ (W' (y i)) (Φ (x i))) →
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i ≤ (1 / 2) * ∑ l, ‖W' l‖ ^ 2 + C * ∑ i, ξ' i) ∧
    (∀ a' : Fin m → Fin k → ℝ, (∀ i, 0 ≤ a' i (y i) ∧ a' i (y i) ≤ C) →
      (∀ i, ∀ j, j ≠ y i → a' i j ≤ 0) → (∀ i, ∑ j, a' i j = 0) →
      ∑ i, a' i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a' i l * a' j l) * inner ℝ (Φ (x i)) (Φ (x j)) ≤
      ∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j))) := by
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
  have hWv : ∀ l, W l = v l := hW
  have hlin : ∑ l, inner ℝ (W l) (v l) = ∑ i, ∑ l, a i l * inner ℝ (W l) (Φ (x i)) := by
    simp only [hv, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
  have hrow : ∀ i, ∑ l, a i l * inner ℝ (W l) (Φ (x i)) = a i (y i) * (1 - ξ i) := by
    intro i
    set s := inner ℝ (W (y i)) (Φ (x i))
    have hsplit : ∑ l, a i l * inner ℝ (W l) (Φ (x i)) =
        a i (y i) * s + ∑ l ∈ Finset.univ.erase (y i), a i l * inner ℝ (W l) (Φ (x i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))]
    have hsum : ∑ l ∈ Finset.univ.erase (y i), a i l = - a i (y i) := by
      have := ha3 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))] at this
      linarith
    have heq : ∑ l ∈ Finset.univ.erase (y i), a i l * inner ℝ (W l) (Φ (x i)) =
        ∑ l ∈ Finset.univ.erase (y i), a i l * (s - 1 + ξ i) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have := hcs1 i l (Finset.ne_of_mem_erase hl)
      linarith
    rw [← Finset.sum_mul, hsum] at heq
    rw [hsplit, heq]
    ring
  have hnorm : ∑ l, inner ℝ (W l) (v l) = ∑ l, ‖v l‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hWv, real_inner_self_eq_norm_sq]
  have hWn : ∑ l, ‖W l‖ ^ 2 = ∑ l, ‖v l‖ ^ 2 := by simp only [hWv]
  have hxi : ∑ i, a i (y i) * ξ i = C * ∑ i, ξ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hcs2 i
    linarith
  have heq : ∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) *
      inner ℝ (Φ (x i)) (Φ (x j)) = (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i := by
    rw [hK, hWn]
    have h1 : ∑ i, a i (y i) * (1 - ξ i) = ∑ l, ‖v l‖ ^ 2 := by
      rw [← hnorm, hlin]
      exact (Finset.sum_congr rfl fun i _ => hrow i).symm
    have h2 : ∑ i, a i (y i) * (1 - ξ i) = ∑ i, a i (y i) - ∑ i, a i (y i) * ξ i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨heq, fun W' ξ' hξ' hf' => ?_, fun a' h1 h2 h3 => ?_⟩
  · rw [← heq]
    exact multiclass_svm_weak_duality Φ x y C W' ξ' hξ' hf' a ha1 ha2 ha3
  · rw [heq]
    exact multiclass_svm_weak_duality Φ x y C W ξ hξ hfeas a' h1 h2 h3
