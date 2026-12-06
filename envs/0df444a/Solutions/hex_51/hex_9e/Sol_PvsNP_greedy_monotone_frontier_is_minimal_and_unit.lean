-- Prove2me | solution 1 for PvsNP.greedy_monotone_frontier_is_minimal_and_unit
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:26:19.108692+00:00
-- url     : https://prove2.me/submissions/04ccafb5-46a6-4932-b413-4d3df493a580

import Mathlib

set_option autoImplicit false

namespace PvsNP.GreedyMonotoneFrontier

def maxWith (floor : ℤ) (lowerBounds : List ℤ) : ℤ :=
  lowerBounds.foldr max floor

theorem maxWith_le_iff (floor cap : ℤ) (lowerBounds : List ℤ) :
    maxWith floor lowerBounds ≤ cap ↔ floor ≤ cap ∧ ∀ x ∈ lowerBounds, x ≤ cap := by
  induction lowerBounds with
  | nil => simp [maxWith]
  | cons x rest ih =>
      change max x (maxWith floor rest) ≤ cap ↔ floor ≤ cap ∧ ∀ p ∈ x :: rest, p ≤ cap
      rw [max_le_iff, ih, List.forall_mem_cons]
      tauto

theorem le_maxWith (floor : ℤ) (lowerBounds : List ℤ) : floor ≤ maxWith floor lowerBounds :=
  ((maxWith_le_iff floor _ lowerBounds).mp le_rfl).1

theorem member_le_maxWith (floor : ℤ) (lowerBounds : List ℤ) (x : ℤ) (member : x ∈ lowerBounds) :
    x ≤ maxWith floor lowerBounds :=
  ((maxWith_le_iff floor _ lowerBounds).mp le_rfl).2 x member

/-- Fold the lower requirements at each time, keeping the frontier from
the previous time as a persistent lower bound. -/
def frontier (initial : ℤ) (required : ℕ → List ℤ) : ℕ → ℤ
  | 0 => maxWith initial (required 0)
  | t + 1 => maxWith (frontier initial required t) (required (t + 1))

theorem frontier_eq_fold (initial : ℤ) (required : ℕ → List ℤ) (t : ℕ) :
    frontier initial required t =
      (List.range (t + 1)).foldl (fun best i => (required i).foldr max best) initial := by
  induction t with
  | zero => simp [frontier, maxWith]
  | succ t previous =>
      rw [frontier, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← previous]
      rfl

theorem frontier_le_iff_past_requirements (initial : ℤ) (required : ℕ → List ℤ)
    (t : ℕ) (cap : ℤ) :
    frontier initial required t ≤ cap ↔
      initial ≤ cap ∧ ∀ j ≤ t, ∀ x ∈ required j, x ≤ cap := by
  induction t with
  | zero =>
      rw [frontier, maxWith_le_iff]
      simp
  | succ t ih =>
      rw [frontier, maxWith_le_iff, ih]
      constructor
      · rintro ⟨⟨base, earlier⟩, current⟩
        refine ⟨base, ?_⟩
        intro j valid
        by_cases before : j ≤ t
        · exact earlier j before
        · have same : j = t + 1 := by omega
          simpa only [same] using current
      · intro all
        exact ⟨⟨all.1, fun j prior => all.2 j (by omega)⟩, all.2 (t+1) le_rfl⟩

theorem requirement_le_frontier (initial : ℤ) (required : ℕ → List ℤ) (t : ℕ) (x : ℤ)
    (present : x ∈ required t) : x ≤ frontier initial required t := by
  cases t with
  | zero =>
      exact member_le_maxWith initial _ _ present
  | succ t =>
      exact member_le_maxWith (frontier initial required t) _ _ present

theorem frontier_monotone (initial : ℤ) (required : ℕ → List ℤ) :
    Monotone (frontier initial required) := by
  apply monotone_nat_of_le_succ
  intro t
  exact le_maxWith (frontier initial required t) _

/-- Any nondecreasing feasible center lies above the greedy center. -/
theorem frontier_le_any_center (initial : ℤ) (required : ℕ → List ℤ)
    (center : ℕ → ℤ) (nondecreasing : Monotone center) (initialFit : initial ≤ center 0)
    (fit : ∀ t x, x ∈ required t → x ≤ center t) (t : ℕ) :
    frontier initial required t ≤ center t := by
  induction t with
  | zero =>
      exact (maxWith_le_iff initial (center 0) _).mpr ⟨initialFit, fit 0⟩
  | succ t previous =>
      exact (maxWith_le_iff (frontier initial required t) _ _).mpr
        ⟨previous.trans (nondecreasing (Nat.le_succ t)), fit (t + 1)⟩

theorem frontier_unit_increment (initial : ℤ) (required : ℕ → List ℤ)
    (unit : ∀ t x, x ∈ required (t + 1) → ∃ y ∈ required t, x ≤ y + 1) (t : ℕ) :
    frontier initial required (t + 1) = frontier initial required t ∨
    frontier initial required (t + 1) = frontier initial required t + 1 := by
  have lower : frontier initial required t ≤ frontier initial required (t + 1) :=
    frontier_monotone initial required (Nat.le_succ t)
  have upper : frontier initial required (t + 1) ≤ frontier initial required t + 1 := by
    apply (maxWith_le_iff (frontier initial required t) _ _).mpr
    refine ⟨by omega, ?_⟩
    intro x hx
    obtain ⟨y, hy, rise⟩ := unit t x hx
    have before := requirement_le_frontier initial required t y hy
    omega
  omega

/-- The greedy center also satisfies every upper bound satisfied by some
nondecreasing center with the same lower requirements. -/
theorem frontier_preserves_feasible_windows (initial : ℤ) (req cap : ℕ → List ℤ)
    (center : ℕ → ℤ) (nondecreasing : Monotone center) (initialFit : initial ≤ center 0)
    (lower : ∀ t x, x ∈ req t → x ≤ center t)
    (upper : ∀ t x, x ∈ cap t → center t ≤ x) :
    Monotone (frontier initial req) ∧
      (∀ t x, x ∈ req t → x ≤ frontier initial req t) ∧
      (∀ t x, x ∈ cap t → frontier initial req t ≤ x) := by
  exact ⟨frontier_monotone initial req, requirement_le_frontier initial req,
    fun t x inCap => (frontier_le_any_center initial req center nondecreasing initialFit lower t).trans
      (upper t x inCap)⟩

def ceilDiv (x scale : ℤ) : ℤ := -((-x) / scale)

theorem ceil_div_constraint (scale x bound : ℤ) (positive : 0 < scale) :
    ceilDiv x scale ≤ bound ↔ x ≤ bound * scale := by
  unfold ceilDiv
  calc
    _ ↔ -bound ≤ (-x) / scale := by omega
    _ ↔ (-bound) * scale ≤ -x := Int.le_ediv_iff_mul_le positive
    _ ↔ _ := by rw [neg_mul, neg_le_neg_iff]

theorem scaled_requirement_increases_at_most_one (scale x y : ℤ)
    (positive : 0 < scale) (advance : y ≤ x + 1) :
    ceilDiv y scale ≤ ceilDiv x scale + 1 := by
  have before := (ceil_div_constraint scale x (ceilDiv x scale) positive).mp le_rfl
  apply (ceil_div_constraint scale y (ceilDiv x scale + 1) positive).mpr
  rw [add_mul, one_mul]
  omega

end PvsNP.GreedyMonotoneFrontier

theorem solution (initial : ℤ) (required : ℕ → List ℤ) (center : ℕ → ℤ)
    (nondecreasing : Monotone center) (initialFit : initial ≤ center 0)
    (fit : ∀ t x, x ∈ required t → x ≤ center t)
    (unit : ∀ t x, x ∈ required (t + 1) → ∃ y ∈ required t, x ≤ y + 1) :
    let frontier := fun t => (List.range (t + 1)).foldl
      (fun best i => (required i).foldr max best) initial
    ∀ t, frontier t ≤ center t ∧
      (frontier (t + 1) = frontier t ∨ frontier (t + 1) = frontier t + 1) := by
  dsimp only
  intro t
  have lower := PvsNP.GreedyMonotoneFrontier.frontier_le_any_center
    initial required center nondecreasing initialFit fit t
  have rise := PvsNP.GreedyMonotoneFrontier.frontier_unit_increment initial required unit t
  simpa only [PvsNP.GreedyMonotoneFrontier.frontier_eq_fold] using And.intro lower rise
