-- Prove2me | solution 1 for FoundationsML.MultiClass.structured_m3n_svmstruct_surrogate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:41.416925+00:00
-- url     : https://prove2.me/submissions/33f41ba4-2b16-4ce7-8c6e-8beb405806b2

import Mathlib

theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {N : ℕ}
    (Φ : X → Y → EuclideanSpace ℝ (Fin N)) (L : Y → Y → ℝ)
    (hL0 : ∀ y y', 0 ≤ L y y') (hLd : ∀ y, L y y = 0)
    (w : EuclideanSpace ℝ (Fin N)) (x : X) (yi : Y) (y' : Y)
    (hy' : ∀ y, inner ℝ w (Φ x y) ≤ inner ℝ w (Φ x y')) :
    L yi y' ≤ (Finset.univ.erase yi).sup' (Finset.univ_nontrivial.erase_nonempty) (fun y =>
      max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) ∧
    L yi y' ≤ (Finset.univ.erase yi).sup' (Finset.univ_nontrivial.erase_nonempty) (fun y =>
      L yi y * max 0 (1 - inner ℝ w (Φ x yi - Φ x y))) := by
  by_cases h : y' = yi
  · subst h
    rw [hLd]
    obtain ⟨z, hz⟩ := exists_ne y'
    have hzmem : z ∈ Finset.univ.erase y' := Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
    constructor
    · exact le_trans (le_max_left _ _) (Finset.le_sup' (fun y =>
        max 0 (L y' y - inner ℝ w (Φ x y' - Φ x y))) hzmem)
    · exact le_trans (mul_nonneg (hL0 _ _) (le_max_left _ _)) (Finset.le_sup' (fun y =>
        L y' y * max 0 (1 - inner ℝ w (Φ x y' - Φ x y))) hzmem)
  · have hmem : y' ∈ Finset.univ.erase yi := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    have hd : inner ℝ w (Φ x yi - Φ x y') ≤ 0 := by
      rw [inner_sub_right]; linarith [hy' yi]
    constructor
    · refine le_trans ?_ (Finset.le_sup' (fun y =>
        max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) hmem)
      exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (Finset.le_sup' (fun y =>
        L yi y * max 0 (1 - inner ℝ w (Φ x yi - Φ x y))) hmem)
      have : 1 ≤ max 0 (1 - inner ℝ w (Φ x yi - Φ x y')) := le_trans (by linarith) (le_max_right _ _)

      nlinarith [hL0 yi y']
