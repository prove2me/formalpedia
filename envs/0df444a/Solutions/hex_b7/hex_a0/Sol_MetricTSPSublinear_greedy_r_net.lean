-- Prove2me | solution 1 for MetricTSPSublinear.greedy_r_net
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:21.339589+00:00
-- url     : https://prove2.me/submissions/9e001c68-9ec5-44a3-baaf-2d77335f807d

import Mathlib

theorem solution {X : Type} [DecidableEq X] (d : X → X → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (hzero : ∀ v, d v v = 0) (r : ℝ) (hr : 0 ≤ r) (L : List X) :
    let res := L.foldl (fun (p : Finset X × ℕ) v =>
      (if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1, p.2 + p.1.card)) (∅, 0)
    res.1 ⊆ L.toFinset ∧
    (∀ v ∈ L, ∃ u ∈ res.1, d v u ≤ r) ∧
    (∀ u ∈ res.1, ∀ w ∈ res.1, u ≠ w → r < d u w) ∧
    res.2 ≤ L.length * res.1.card := by
  intro res
  set step := fun (p : Finset X × ℕ) (v : X) =>
    ((if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1), p.2 + p.1.card) with hstep
  have key : ∀ (L : List X) (N0 : Finset X) (c0 : ℕ),
      (∀ u ∈ N0, ∀ w ∈ N0, u ≠ w → r < d u w) →
      let q := L.foldl step (N0, c0)
      N0 ⊆ q.1 ∧ q.1 ⊆ N0 ∪ L.toFinset ∧ (∀ v ∈ L, ∃ u ∈ q.1, d v u ≤ r) ∧
        (∀ u ∈ q.1, ∀ w ∈ q.1, u ≠ w → r < d u w) ∧ q.2 ≤ c0 + L.length * q.1.card := by
    intro L
    induction L with
    | nil => intro N0 c0 hsep; simp only [List.foldl_nil]; refine ⟨le_rfl, by simp, by simp, hsep, by simp⟩
    | cons v L ih =>
      intro N0 c0 hsep
      simp only [List.foldl_cons]
      set N1 := (if ∀ u ∈ N0, r < d v u then insert v N0 else N0) with hN1
      have hstep1 : step (N0, c0) v = (N1, c0 + N0.card) := rfl
      rw [hstep1]
      have hsep1 : ∀ u ∈ N1, ∀ w ∈ N1, u ≠ w → r < d u w := by
        rw [hN1]
        split_ifs with hc
        · intro u hu w hw huw
          rw [Finset.mem_insert] at hu hw
          rcases hu with rfl | hu <;> rcases hw with rfl | hw
          · exact absurd rfl huw
          · exact hc w hw
          · rw [hsymm]; exact hc u hu
          · exact hsep u hu w hw huw
        · exact hsep
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih N1 (c0 + N0.card) hsep1
      have hN01 : N0 ⊆ N1 := by
        rw [hN1]; split_ifs
        · exact Finset.subset_insert _ _
        · exact le_rfl
      refine ⟨hN01.trans h1, ?_, ?_, h4, ?_⟩
      · intro x hx
        have := h2 hx
        rw [Finset.mem_union] at this ⊢
        rcases this with h | h
        · rw [hN1] at h
          split_ifs at h
          · rw [Finset.mem_insert] at h
            rcases h with rfl | h
            · right; simp
            · left; exact h
          · left; exact h
        · right; simp [List.mem_toFinset.mp h]
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · by_cases hc : ∀ u ∈ N0, r < d x u
          · refine ⟨x, h1 ?_, by rw [hzero]; exact hr⟩
            rw [hN1, if_pos hc]; exact Finset.mem_insert_self _ _
          · push Not at hc
            obtain ⟨u, hu, hdu⟩ := hc
            exact ⟨u, h1 (hN01 hu), hdu⟩
        · exact h3 x hx
      · have hc := Finset.card_le_card (hN01.trans h1)
        simp only [List.length_cons]
        nlinarith
  obtain ⟨-, h2, h3, h4, h5⟩ := key L ∅ 0 (by simp)
  refine ⟨fun x hx => by simpa using h2 hx, h3, h4, by simpa using h5⟩
