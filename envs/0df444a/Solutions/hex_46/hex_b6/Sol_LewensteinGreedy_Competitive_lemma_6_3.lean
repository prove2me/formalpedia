-- Prove2me | solution 1 for LewensteinGreedy.Competitive.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:53:14.009846+00:00
-- url     : https://prove2.me/submissions/315cd5c7-4751-4aa8-ba34-5fd1a2d90e1c

import Mathlib
import Definitions.hex_e4.hex_5f.Def_LewensteinGreedy_Competitive_Geometry

open LewensteinGreedy.Competitive

lemma lewenstein_6_3_key (P : Finset (ℝ × ℝ)) (π : ℝ → ℝ) (hP : ArboreallySatisfied P)
    (hπ : MonotoneOn π (P.image Prod.fst : Set ℝ)) (p q : ℝ × ℝ) (hp : p ∈ P) (hq : q ∈ P)
    (hlt : π p.1 < π q.1) (hne : p.2 ≠ q.2) :
    ∃ z ∈ projectColumns π P, z ≠ (π p.1, p.2) ∧ z ≠ (π q.1, q.2) ∧
      π p.1 ≤ z.1 ∧ z.1 ≤ π q.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2 := by
  have hcol : ∀ r ∈ P, r.1 ∈ (P.image Prod.fst : Set ℝ) := fun r hr => by
    simp only [Finset.coe_image]; exact ⟨r, hr, rfl⟩
  set A := P.filter (fun r => r.2 = p.2 ∧ π r.1 = π p.1) with hA
  set B := P.filter (fun r => r.2 = q.2 ∧ π r.1 = π q.1) with hB
  obtain ⟨p0, hp0A, hp0max⟩ := A.exists_max_image Prod.fst ⟨p, by simp [hA, hp]⟩
  obtain ⟨q0, hq0B, hq0min⟩ := B.exists_min_image Prod.fst ⟨q, by simp [hB, hq]⟩
  simp only [hA, hB, Finset.mem_filter] at hp0A hq0B
  obtain ⟨hp0, hp02, hp0π⟩ := hp0A
  obtain ⟨hq0, hq02, hq0π⟩ := hq0B
  have hlt0 : p0.1 < q0.1 := by
    by_contra h
    rw [not_lt] at h
    have := hπ (hcol q0 hq0) (hcol p0 hp0) h
    linarith
  obtain ⟨z, hz, hzp, hzq, h1, h2, h3, h4⟩ :=
    hP p0 hp0 q0 hq0 hlt0.ne (by rw [hp02, hq02]; exact hne)
  rw [min_eq_left hlt0.le] at h1
  rw [max_eq_right hlt0.le] at h2
  rw [hp02, hq02] at h3 h4
  have hπ1 : π p0.1 ≤ π z.1 := hπ (hcol p0 hp0) (hcol z hz) h1
  have hπ2 : π z.1 ≤ π q0.1 := hπ (hcol z hz) (hcol q0 hq0) h2
  refine ⟨(π z.1, z.2), Finset.mem_image_of_mem _ hz, ?_, ?_, by simpa [hp0π] using hπ1,
    by simpa [hq0π] using hπ2, h3, h4⟩
  · intro he
    simp only [Prod.mk.injEq] at he
    have hzA : z ∈ A := by simp [hA, hz, he.1, he.2]
    have := hp0max z hzA
    exact hzp (Prod.ext (le_antisymm this h1) (by rw [he.2, hp02]))
  · intro he
    simp only [Prod.mk.injEq] at he
    have hzB : z ∈ B := by simp [hB, hz, he.1, he.2]
    have := hq0min z hzB
    exact hzq (Prod.ext (le_antisymm h2 this) (by rw [he.2, hq02]))

theorem solution (P : Finset (ℝ × ℝ)) (π : ℝ → ℝ) (hP : ArboreallySatisfied P)
    (hπ : MonotoneOn π (P.image Prod.fst : Set ℝ)) :
    ArboreallySatisfied (projectColumns π P) ∧ (projectColumns π P).card ≤ P.card := by
  refine ⟨?_, Finset.card_image_le⟩
  intro p' hp' q' hq' hcol hrow
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
  simp only at hcol hrow ⊢
  rcases lt_or_gt_of_ne hcol with h | h
  · obtain ⟨z, hz, h1, h2, h3, h4, h5, h6⟩ := lewenstein_6_3_key P π hP hπ p q hp hq h hrow
    exact ⟨z, hz, h1, h2, by rw [min_eq_left h.le]; exact h3, by rw [max_eq_right h.le]; exact h4,
      h5, h6⟩
  · obtain ⟨z, hz, h1, h2, h3, h4, h5, h6⟩ :=
      lewenstein_6_3_key P π hP hπ q p hq hp h (Ne.symm hrow)
    exact ⟨z, hz, h2, h1, by rw [min_eq_right h.le]; exact h3, by rw [max_eq_left h.le]; exact h4,
      by rw [min_comm]; exact h5, by rw [max_comm]; exact h6⟩
