-- Prove2me | solution 1 for MRW20.lemma_B1_false
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:47:23.776707+00:00
-- url     : https://prove2.me/submissions/17cc56da-5971-4216-9ab6-81fd9a917805

import Mathlib
import Definitions.hex_2f.hex_8a.Def_Tile_Geometry_RealPlane_DirectionFrame
import Definitions.hex_97.hex_01.Def_Tile_Geometry_RealPlane_HopfThreeContinua
import Definitions.hex_a8.hex_0d.Def_Tile_Geometry_RealPlane_JordanBridge
import Definitions.hex_38.hex_3b.Def_Tile_MRW20_Errata_LemmaB1

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.MRW20.Errata.LemmaB1
section

namespace Tile.MRW20.Errata

open Set

/-- Translation commutes with interior. -/
theorem interior_shift (v : Plane) (S : Set Plane) :
    interior (shift v S) = shift v (interior S) := by
  simpa [shift] using ((Homeomorph.addRight v).image_interior S).symm

/-- The interior of one closed unit square is its open unit square. -/
theorem interior_square (a b : ℝ) :
    interior (square a b) = Ioo a (a + 1) ×ˢ Ioo b (b + 1) := by
  rw [square, interior_prod_eq, interior_Icc, interior_Icc]

theorem square_isClosed (a b : ℝ) : IsClosed (square a b) := by
  exact isClosed_Icc.prod isClosed_Icc

theorem square_isBounded (a b : ℝ) :
    Bornology.IsBounded (square a b) := by
  exact (Metric.isBounded_Icc a (a + 1)).prod
    (Metric.isBounded_Icc b (b + 1))

theorem square_isPathConnected (a b : ℝ) :
    IsPathConnected (square a b) := by
  have hConvex : Convex ℝ (Icc a (a + 1) ×ˢ Icc b (b + 1)) :=
    (convex_Icc a (a + 1)).prod (convex_Icc b (b + 1))
  have hNonempty : (Icc a (a + 1) ×ˢ Icc b (b + 1)).Nonempty := by
    refine ⟨(a, b), ?_⟩
    change (a ≤ a ∧ a ≤ a + 1) ∧ (b ≤ b ∧ b ≤ b + 1)
    constructor <;> constructor <;> linarith
  simpa [square] using hConvex.isPathConnected hNonempty

theorem openSquare_subset_square (a b : ℝ) :
    Ioo a (a + 1) ×ˢ Ioo b (b + 1) ⊆ square a b := by
  intro p hp
  rcases p with ⟨x, y⟩
  have hp' :
      (a < x ∧ x < a + 1) ∧ (b < y ∧ y < b + 1) := by
    simpa using hp
  change (a ≤ x ∧ x ≤ a + 1) ∧ (b ≤ y ∧ y ≤ b + 1)
  exact ⟨⟨hp'.1.1.le, hp'.1.2.le⟩, ⟨hp'.2.1.le, hp'.2.2.le⟩⟩

theorem uLow_isOpen : IsOpen uLow := by
  exact isOpen_Ioo.prod isOpen_Ioo

theorem uMid_isOpen : IsOpen uMid := by
  exact isOpen_Ioo.prod isOpen_Ioo

theorem uRight_isOpen : IsOpen uRight := by
  exact isOpen_Ioo.prod isOpen_Ioo

/-- `badS` is closed. -/
theorem badS_isClosed : IsClosed badS := by
  simpa [badS] using
    ((square_isClosed (0 : ℝ) 0).union (square_isClosed 1 1)).union
      (square_isClosed 2 0)

/-- `badS` is bounded. -/
theorem badS_isBounded : Bornology.IsBounded badS := by
  simpa [badS] using
    ((square_isBounded (0 : ℝ) 0).union (square_isBounded 1 1)).union
      (square_isBounded 2 0)

/-- The closed three-square union is path-connected, through its two corner contacts. -/
theorem badS_isPathConnected : IsPathConnected badS := by
  have hLow : IsPathConnected (square (0 : ℝ) 0) := square_isPathConnected 0 0
  have hMid : IsPathConnected (square (1 : ℝ) 1) := square_isPathConnected 1 1
  have hRight : IsPathConnected (square (2 : ℝ) 0) := square_isPathConnected 2 0
  have hLowMidContact : (square (0 : ℝ) 0 ∩ square 1 1).Nonempty := by
    refine ⟨((1 : ℝ), (1 : ℝ)), ?_, ?_⟩ <;> norm_num [square]
  have hLowMid : IsPathConnected (square (0 : ℝ) 0 ∪ square 1 1) :=
    hLow.union hMid hLowMidContact
  have hMidRightContact :
      ((square (0 : ℝ) 0 ∪ square 1 1) ∩ square 2 0).Nonempty := by
    refine ⟨((2 : ℝ), (1 : ℝ)), ?_, ?_⟩
    · exact Or.inr (by norm_num [square])
    · norm_num [square]
  simpa [badS] using hLowMid.union hRight hMidRightContact

/-- Hence `badS` is connected. -/
theorem badS_isConnected : IsConnected badS :=
  badS_isPathConnected.isConnected

/-- For two closed sets, any interior point of their union is in one of the
individual interiors, except possibly in their intersection. -/
theorem mem_interior_union_closed_cases
    {S T : Set Plane} (hS : IsClosed S) (hT : IsClosed T) {p : Plane}
    (hp : p ∈ interior (S ∪ T)) :
    p ∈ interior S ∨ p ∈ interior T ∨ p ∈ S ∩ T := by
  have hLeft : p ∈ S ∪ interior T := hS.interior_union_left hp
  have hRight : p ∈ interior S ∪ T := hT.interior_union_right hp
  rcases hLeft with hpS | hpInteriorT
  · rcases hRight with hpInteriorS | hpT
    · exact Or.inl hpInteriorS
    · exact Or.inr (Or.inr ⟨hpS, hpT⟩)
  · exact Or.inr (Or.inl hpInteriorT)

/-- The left corner contact `(1,1)` is not an interior point of `badS`. -/
theorem leftContact_not_mem_interior :
    ((1 : ℝ), (1 : ℝ)) ∉ interior badS := by
  intro hp
  obtain ⟨ε, hε, hBall⟩ :=
    Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have hNear :
      ((1 - ε / 2, 1 + ε / 2) : Plane) ∈
        Metric.ball ((1 : ℝ), (1 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hMem := hBall hNear
  change ((1 - ε / 2, 1 + ε / 2) : Plane) ∈
    square 0 0 ∪ square 1 1 ∪ square 2 0 at hMem
  rcases hMem with (hLow | hMid) | hRight
  · have hBounds := hLow
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.2.2]
  · have hBounds := hMid
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.1.1]
  · have hBounds := hRight
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.1.1]

/-- The right corner contact `(2,1)` is not an interior point of `badS`. -/
theorem rightContact_not_mem_interior :
    ((2 : ℝ), (1 : ℝ)) ∉ interior badS := by
  intro hp
  obtain ⟨ε, hε, hBall⟩ :=
    Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have hNear :
      ((2 + ε / 2, 1 + ε / 2) : Plane) ∈
        Metric.ball ((2 : ℝ), (1 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hMem := hBall hNear
  change ((2 + ε / 2, 1 + ε / 2) : Plane) ∈
    square 0 0 ∪ square 1 1 ∪ square 2 0 at hMem
  rcases hMem with (hLow | hMid) | hRight
  · have hBounds := hLow
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.1.2]
  · have hBounds := hMid
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.1.2]
  · have hBounds := hRight
    simp only [square, Set.mem_prod, Set.mem_Icc] at hBounds
    linarith [hBounds.2.2]

theorem low_middle_inter_eq {p : Plane}
    (hp : p ∈ square 0 0 ∩ square 1 1) : p = ((1 : ℝ), (1 : ℝ)) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hLow, hMid⟩
  have hLowBounds := hLow
  simp only [square, Set.mem_prod, Set.mem_Icc] at hLowBounds
  have hMidBounds := hMid
  simp only [square, Set.mem_prod, Set.mem_Icc] at hMidBounds
  have hx : x = 1 := by linarith [hLowBounds.1.2, hMidBounds.1.1]
  have hy : y = 1 := by linarith [hLowBounds.2.2, hMidBounds.2.1]
  exact Prod.ext hx hy

theorem low_middle_right_inter_eq {p : Plane}
    (hp : p ∈ (square 0 0 ∪ square 1 1) ∩ square 2 0) :
    p = ((2 : ℝ), (1 : ℝ)) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hPair, hRight⟩
  have hRightBounds := hRight
  simp only [square, Set.mem_prod, Set.mem_Icc] at hRightBounds
  rcases hPair with hLow | hMid
  · have hLowBounds := hLow
    simp only [square, Set.mem_prod, Set.mem_Icc] at hLowBounds
    exfalso
    linarith [hLowBounds.1.2, hRightBounds.1.1]
  · have hMidBounds := hMid
    simp only [square, Set.mem_prod, Set.mem_Icc] at hMidBounds
    have hx : x = 2 := by linarith [hMidBounds.1.2, hRightBounds.1.1]
    have hy : y = 1 := by linarith [hMidBounds.2.1, hRightBounds.2.2]
    exact Prod.ext hx hy

/-- Exact interior formula for the counterexample. -/
theorem badS_interior : interior badS = uLow ∪ uMid ∪ uRight := by
  apply Set.Subset.antisymm
  · intro p hp
    have hpOuter :
        p ∈ interior ((square 0 0 ∪ square 1 1) ∪ square 2 0) := by
      simpa [badS] using hp
    have hOuter := mem_interior_union_closed_cases
      ((square_isClosed (0 : ℝ) 0).union (square_isClosed 1 1))
      (square_isClosed 2 0) hpOuter
    rcases hOuter with hPair | hRest
    · have hInner := mem_interior_union_closed_cases
        (square_isClosed (0 : ℝ) 0) (square_isClosed 1 1) hPair
      rcases hInner with hLow | hInnerRest
      · exact Or.inl (Or.inl (by
          simpa [interior_square, uLow] using hLow))
      · rcases hInnerRest with hMid | hContact
        · exact Or.inl (Or.inr (by
            simpa [interior_square, uMid, one_add_one_eq_two] using hMid))
        · have hEq := low_middle_inter_eq hContact
          subst p
          exfalso
          exact leftContact_not_mem_interior (by
            simpa [badS] using hpOuter)
    · rcases hRest with hRight | hContact
      · exact Or.inr (by
          have h3 : (2 : ℝ) + 1 = 3 := by norm_num
          simpa [interior_square, uRight, h3] using hRight)
      · have hEq := low_middle_right_inter_eq hContact
        subst p
        exfalso
        exact rightContact_not_mem_interior (by
          simpa [badS] using hpOuter)
  · refine interior_maximal ?_ ?_
    · intro p hp
      change p ∈ (square 0 0 ∪ square 1 1) ∪ square 2 0
      rcases hp with hPair | hRight
      · rcases hPair with hLow | hMid
        · exact Or.inl (Or.inl
            ((openSquare_subset_square (0 : ℝ) 0) (by
              simpa [uLow] using hLow)))
        · exact Or.inl (Or.inr
            ((openSquare_subset_square (1 : ℝ) 1) (by
              have h2 : (1 : ℝ) + 1 = 2 := by norm_num
              rw [h2]; exact hMid)))
      · exact Or.inr
          ((openSquare_subset_square (2 : ℝ) 0) (by
            have h3 : (2 : ℝ) + 1 = 3 := by norm_num
            have h1 : (0 : ℝ) + 1 = 1 := by norm_num
            rw [h3, h1]; exact hRight))
    · exact (uLow_isOpen.union uMid_isOpen).union uRight_isOpen

/-- `badS` is regular closed. -/
theorem badS_regularClosed : closure (interior badS) = badS := by
  have hZeroOne : (0 : ℝ) ≠ 1 := by norm_num
  have hOneTwo : (1 : ℝ) ≠ 2 := by norm_num
  have hTwoThree : (2 : ℝ) ≠ 3 := by norm_num
  rw [badS_interior]
  simp [uLow, uMid, uRight, badS, square, closure_union, closure_prod_eq,
    closure_Ioo hZeroOne, closure_Ioo hOneTwo, closure_Ioo hTwoThree]
  norm_num

/-- The first translate has disjoint interior from `badS`. -/
theorem badS_not_overlap_firstShift : ¬ Overlap badS (shift badV badS) := by
  rintro ⟨p, hp, hpShift⟩
  rw [badS_interior] at hp
  rw [interior_shift, badS_interior] at hpShift
  change p ∈ (fun q : Plane => q + badV) '' ((uLow ∪ uMid) ∪ uRight) at hpShift
  rcases hpShift with ⟨q, hq, hqp⟩
  subst p
  rcases q with ⟨x, y⟩
  simp [uLow, uMid, uRight, badV, Prod.mk_add_mk] at hp hq
  rcases hp with (hp | hp) | hp <;>
    rcases hq with (hq | hq) | hq <;>
      rcases hp with ⟨⟨hpXLower, hpXUpper⟩, ⟨hpYLower, hpYUpper⟩⟩ <;>
        rcases hq with ⟨⟨hqXLower, hqXUpper⟩, ⟨hqYLower, hqYUpper⟩⟩ <;>
          linarith

/-- The second translate overlaps `badS`; in fact the translated lower-left
open square lands on the lower-right open square. -/
theorem badS_overlap_secondShift :
    Overlap badS (shift ((2 : ℝ) • badV) badS) := by
  refine ⟨((5 / 2 : ℝ), (1 / 2 : ℝ)), ?_, ?_⟩
  · rw [badS_interior]
    exact Or.inr (by norm_num [uRight])
  · rw [interior_shift, badS_interior]
    change ((5 / 2 : ℝ), (1 / 2 : ℝ)) ∈
      (fun q : Plane => q + ((2 : ℝ) • badV)) ''
        ((uLow ∪ uMid) ∪ uRight)
    refine ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ?_, ?_⟩
    · exact Or.inl (Or.inl (by norm_num [uLow]))
    · norm_num [badV, Prod.smul_mk, Prod.mk_add_mk]

/--
**MRW20 Appendix B, Lemma B.1 (printed as Lemma 6.3 of Demaine et al.,
arXiv:1212.4756):**

“Consider a two-dimensional, bounded, connected, regular closed set `S`, i.e.
`S` is equal to the topological closure of its interior points. Suppose `S` is
translated by a vector `v` to obtain shape `S_v`, such that `S` and `S_v` do not
overlap. Then the shape `S_{c*v}` obtained by translating `S` by `c*v` for any
integer `c ≠ 0` also does not overlap `S`.”

With `Overlap` fixed to mean intersection of interiors, the universal statement
is false.
-/
theorem lemmaB1_false : ¬ (∀ (S : Set Plane) (v : Plane),
    IsClosed S → Bornology.IsBounded S → IsConnected S →
    closure (interior S) = S → ¬ Overlap S (shift v S) →
    ∀ c : ℤ, c ≠ 0 →
      ¬ Overlap S (shift ((c : ℝ) • v) S)) := by
  intro h
  have hNoOverlap := h badS badV badS_isClosed badS_isBounded
    badS_isConnected badS_regularClosed badS_not_overlap_firstShift
    (2 : ℤ) (by norm_num)
  apply hNoOverlap
  simpa using badS_overlap_secondShift

end Tile.MRW20.Errata



end

theorem solution :
    ¬ ∀ (S : Set (ℝ × ℝ)) (v : ℝ × ℝ),
      IsClosed S → Bornology.IsBounded S → IsConnected S → closure (interior S) = S →
      ¬ (interior S ∩ interior ((fun p => p + v) '' S)).Nonempty →
      ∀ c : ℤ, c ≠ 0 →
        ¬ (interior S ∩ interior ((fun p => p + (c : ℝ) • v) '' S)).Nonempty :=
  Tile.MRW20.Errata.lemmaB1_false
