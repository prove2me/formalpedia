-- Prove2me | solution 1 for Sublemma.MO.mo_31315
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:14:34.558485+00:00
-- url     : https://prove2.me/submissions/248a6a20-e92d-4b21-ba7e-aa275d5e371d

import Mathlib
import Definitions.hex_f0.hex_48.Def_Sublemma_Rem_mo_31315

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

namespace MO31315

/-- A squared-distance bound controls each coordinate separately. -/
theorem coord_le {S : Set Point} (h : ∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1)
    (x : Point) (hx : x ∈ S) (y : Point) (hy : y ∈ S) :
    x.1 - y.1 ≤ 1 ∧ x.2 - y.2 ≤ 1 := by
  have hs := h x hx y hy
  simp only [sqDist] at hs
  have h1 := sq_nonneg (x.1 - y.1)
  have h2 := sq_nonneg (x.2 - y.2)
  constructor <;> nlinarith

theorem part1 (S : Set Point) (h : ∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) :
    ∃ a b : ℝ, S ⊆ box a b := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨p, hp⟩
  · exact ⟨0, 0, by simp⟩
  refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), ?_⟩
  have hAne : (Prod.fst '' S).Nonempty := ⟨p.1, p, hp, rfl⟩
  have hBne : (Prod.snd '' S).Nonempty := ⟨p.2, p, hp, rfl⟩
  have hAbdd : BddBelow (Prod.fst '' S) := by
    refine ⟨p.1 - 1, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have := (coord_le h p hp x hx).1
    linarith
  have hBbdd : BddBelow (Prod.snd '' S) := by
    refine ⟨p.2 - 1, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have := (coord_le h p hp x hx).2
    linarith
  intro x hx
  refine ⟨csInf_le hAbdd ⟨x, hx, rfl⟩, ?_, csInf_le hBbdd ⟨x, hx, rfl⟩, ?_⟩
  · have : x.1 - 1 ≤ sInf (Prod.fst '' S) := by
      refine le_csInf hAne ?_
      rintro z ⟨y, hy, rfl⟩
      have := (coord_le h x hx y hy).1
      linarith
    linarith
  · have : x.2 - 1 ≤ sInf (Prod.snd '' S) := by
      refine le_csInf hBne ?_
      rintro z ⟨y, hy, rfl⟩
      have := (coord_le h x hx y hy).2
      linarith
    linarith

theorem part2 (a b : ℝ) (x : Point) (hx : x ∈ box a b) (y : Point) (hy : y ∈ box a b) :
    sqDist x y ≤ 2 := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have h1 : (x.1 - y.1)^2 ≤ 1 := by nlinarith
  have h2 : (x.2 - y.2)^2 ≤ 1 := by nlinarith
  simp only [sqDist]
  linarith

end MO31315

theorem solution :
    (∀ S : Set Point, (∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1) →
      ∃ a b : ℝ, S ⊆ box a b) ∧
    (∀ a b : ℝ, ∀ x ∈ box a b, ∀ y ∈ box a b, sqDist x y ≤ 2) :=
  ⟨MO31315.part1, MO31315.part2⟩
