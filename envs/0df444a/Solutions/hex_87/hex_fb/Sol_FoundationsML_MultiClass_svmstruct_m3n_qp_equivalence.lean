-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_m3n_qp_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:47.217566+00:00
-- url     : https://prove2.me/submissions/c2c70121-37c6-41a3-9c8d-55529c6f2970

import Mathlib

theorem solution {X Y F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → Y → F) (L : Y → Y → ℝ) (hL : ∀ a b, 0 ≤ L a b) (C : ℝ) (hC : 0 ≤ C)
    (x : Fin m → X) (y : Fin m → Y) (w : F) :
    IsLeast {v : ℝ | ∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧
        (∀ i, ∀ y' ≠ y i, L (y i) y' * (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')) ≤ ξ i) ∧
        v = (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, ξ i}
      ((1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun y' => L (y i) y' * max 0 (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')))) ∧
    IsLeast {v : ℝ | ∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧
        (∀ i, ∀ y' ≠ y i, L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y') ≤ ξ i) ∧
        v = (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, ξ i}
      ((1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun y' => max 0 (L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')))) := by
  have hne : ∀ i, (Finset.univ.erase (y i)).Nonempty := fun i =>
    (Finset.univ_nontrivial (α := Y)).erase_nonempty
  constructor
  · constructor
    · refine ⟨fun i => (Finset.univ.erase (y i)).sup' (hne i)
        (fun y' => L (y i) y' * max 0 (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))),
        fun i => ?_, fun i y' hy' => ?_, rfl⟩
      · obtain ⟨b, hb⟩ := hne i
        dsimp only
        exact Finset.le_sup'_of_le _ hb (mul_nonneg (hL _ _) (le_max_left _ _))
      · dsimp only
        exact Finset.le_sup'_of_le _ (Finset.mem_erase.2 ⟨hy', Finset.mem_univ _⟩)
          (le_trans (le_refl _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (hL _ _)))
    · rintro v ⟨ξ, h0, h1, rfl⟩
      gcongr with i _
      refine Finset.sup'_le _ _ fun y' hy' => ?_
      have hy'' := (Finset.mem_erase.1 hy').1
      rcases le_total (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')) 0 with h | h
      · rw [max_eq_left h, mul_zero]; exact h0 i
      · rw [max_eq_right h]; exact h1 i y' hy''
  · constructor
    · refine ⟨fun i => (Finset.univ.erase (y i)).sup' (hne i)
        (fun y' => max 0 (L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))),
        fun i => ?_, fun i y' hy' => ?_, rfl⟩
      · obtain ⟨b, hb⟩ := hne i
        dsimp only
        exact Finset.le_sup'_of_le _ hb (le_max_left _ _)
      · dsimp only
        exact Finset.le_sup'_of_le _ (Finset.mem_erase.2 ⟨hy', Finset.mem_univ _⟩)
          (le_max_right _ _)
    · rintro v ⟨ξ, h0, h1, rfl⟩
      gcongr with i _
      exact Finset.sup'_le _ _ fun y' hy' =>
        max_le (h0 i) (h1 i y' (Finset.mem_erase.1 hy').1)
