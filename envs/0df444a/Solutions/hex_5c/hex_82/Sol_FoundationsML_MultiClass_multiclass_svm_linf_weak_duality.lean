-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_linf_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:46:45.122421+00:00
-- url     : https://prove2.me/submissions/2b99a89b-f926-48e1-b8d6-8a344929cc2b

import Mathlib

theorem solution {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (hk : 0 < k) (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0) :
    ∑ i, a i (y i) - (1 / 2) * (∑ l, ‖∑ i, a i l • Φ (x i)‖) ^ 2 ≤
      (1 / 2) * ((Finset.univ : Finset (Fin k)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun l => ‖W l‖) ^ 2 + C * ∑ i, ξ i := by
  set v : Fin k → E := fun l => ∑ i, a i l • Φ (x i) with hv
  set M := (Finset.univ : Finset (Fin k)).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun l => ‖W l‖ with hM
  have hWM : ∀ l, ‖W l‖ ≤ M := fun l => Finset.le_sup' (fun l => ‖W l‖) (Finset.mem_univ l)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hWM ⟨0, hk⟩)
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
  have hinner : ∑ l, inner ℝ (W l) (v l) ≤ M * ∑ l, ‖v l‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    calc inner ℝ (W l) (v l) ≤ ‖W l‖ * ‖v l‖ := real_inner_le_norm _ _
      _ ≤ M * ‖v l‖ := mul_le_mul_of_nonneg_right (hWM l) (norm_nonneg _)
  have hamgm : M * ∑ l, ‖v l‖ ≤ (1 / 2) * M ^ 2 + (1 / 2) * (∑ l, ‖v l‖) ^ 2 := by
    nlinarith [sq_nonneg (M - ∑ l, ‖v l‖)]
  have h1 : ∑ i, a i (y i) * (1 - ξ i) ≤ ∑ l, inner ℝ (W l) (v l) := by
    rw [hlin]; exact Finset.sum_le_sum fun i _ => hrow i
  have hslack : ∑ i, a i (y i) - ∑ i, a i (y i) * (1 - ξ i) ≤ C * ∑ i, ξ i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := ha1 i
    nlinarith [hξ i]
  linarith
