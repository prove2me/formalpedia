-- Prove2me | solution 1 for EmulationTaskReadout.mixed_error_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:26.402791+00:00
-- url     : https://prove2.me/submissions/cb9ad6e3-d6a0-4de6-8dda-a1ccec97ca50

import Mathlib.InformationTheory.Hamming

theorem solution (n e s : Nat) (u v : Fin n → Bool) :
    (∃ (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s ∧
      ((Finset.univ \ mask).filter (fun i => u i ≠ y i)).card ≤ e ∧
      ((Finset.univ \ mask).filter (fun i => v i ≠ y i)).card ≤ e) ↔
    hammingDist u v ≤ 2 * e + s := by
  constructor
  · -- Every position where `u` and `v` disagree is erased, or is an error
    -- of `u` against `y`, or an error of `v` against `y`.
    rintro ⟨mask, y, hmask, hu, hv⟩
    have hsub : Finset.univ.filter (fun i => u i ≠ v i) ⊆
        mask ∪ (Finset.univ \ mask).filter (fun i => u i ≠ y i) ∪
          (Finset.univ \ mask).filter (fun i => v i ≠ y i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hm : i ∈ mask
      · exact Or.inl (Or.inl hm)
      · by_cases h1 : u i = y i
        · exact Or.inr ⟨hm, fun h2 => hi (h1.trans h2.symm)⟩
        · exact Or.inl (Or.inr ⟨hm, h1⟩)
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    unfold hammingDist
    omega
  · -- Split the disagreement set `D` into `A` (|A| ≤ e), `B` (|B| ≤ e) and the
    -- erased rest. Take `y = v` on `A` and `y = u` elsewhere.
    intro h
    classical
    set D := Finset.univ.filter (fun i => u i ≠ v i) with hD
    have hDcard : D.card ≤ 2 * e + s := h
    obtain ⟨A, hAD, hAcard⟩ :=
      Finset.exists_subset_card_eq (show min e D.card ≤ D.card from min_le_right _ _)
    obtain ⟨B, hBD, hBcard⟩ :=
      Finset.exists_subset_card_eq
        (show min e (D \ A).card ≤ (D \ A).card from min_le_right _ _)
    have hDA : (D \ A).card = D.card - A.card := Finset.card_sdiff_of_subset hAD
    refine ⟨(D \ A) \ B, fun i => if i ∈ A then v i else u i, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hBD]
      omega
    · calc _ ≤ A.card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            by_contra hA
            simp [hA] at hi
        _ ≤ e := by rw [hAcard]; exact min_le_left _ _
    · calc _ ≤ B.card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            obtain ⟨hmask, hne⟩ := hi
            by_cases hA : i ∈ A
            · simp [hA] at hne
            · simp only [hA, if_false] at hne
              by_contra hB
              apply hmask
              refine ⟨⟨?_, hA⟩, hB⟩
              simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h' => hne h'.symm
        _ ≤ e := by rw [hBcard]; exact min_le_left _ _
