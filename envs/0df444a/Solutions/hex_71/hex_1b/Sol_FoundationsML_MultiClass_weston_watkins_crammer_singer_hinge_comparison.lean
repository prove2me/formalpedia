-- Prove2me | solution 1 for FoundationsML.MultiClass.weston_watkins_crammer_singer_hinge_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:37:13.511132+00:00
-- url     : https://prove2.me/submissions/76eef0a2-3d40-4253-a6af-78fb03f38efd

import Mathlib

theorem solution {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Y) (C : ℝ) (hC : 0 ≤ C) (W : Y → E) :
    (∀ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) ≤
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ∧
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ≤
      ((Fintype.card Y : ℝ) - 1) * (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))))) ∧
    (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) ≤
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) := by
  have key : ∀ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) ≤
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ∧
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ≤
      ((Fintype.card Y : ℝ) - 1) * (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) := by
    intro i
    set f : Y → ℝ := fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))
    have hne : (Finset.univ.erase (y i)).Nonempty := Finset.univ_nontrivial.erase_nonempty
    constructor
    · refine Finset.sup'_le _ _ fun l hl => ?_
      exact Finset.single_le_sum (f := f) (fun j _ => le_max_left _ _) hl
    · have hcard : ((Finset.univ.erase (y i)).card : ℝ) = (Fintype.card Y : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Nat.cast_sub Fintype.card_pos]
        simp
      rw [← hcard]
      have := Finset.sum_le_card_nsmul (Finset.univ.erase (y i)) f
        ((Finset.univ.erase (y i)).sup' hne f) (fun l hl => Finset.le_sup' f hl)
      simpa [nsmul_eq_mul] using this
  refine ⟨key, ?_⟩
  gcongr with i _
  exact (key i).1
