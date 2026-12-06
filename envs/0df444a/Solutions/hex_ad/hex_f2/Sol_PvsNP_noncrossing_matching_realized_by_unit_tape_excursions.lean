-- Prove2me | solution 1 for PvsNP.noncrossing_matching_realized_by_unit_tape_excursions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:31.498944+00:00
-- url     : https://prove2.me/submissions/cac54118-578b-47b3-8016-9ad8ae444d1d

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.VisitArcPages

/-- A native tape head moves at most one integer position each tick. -/
def UnitWalk (p : ℕ → ℤ) : Prop := ∀ t, p t - 1 ≤ p (t+1) ∧ p (t+1) ≤ p t + 1

/-- The two chronological endpoints are consecutive visits to one cell. -/
def VisitArc (p : ℕ → ℤ) (l r : ℕ) : Prop :=
  l < r ∧ p l = p r ∧ ∀ t, l < t → t < r → p t ≠ p l

/-- The right direction is used for an immediate return, which has no
interior and cannot strictly cross any chronological edge. -/
def OnPage (p : ℕ → ℤ) (l r : ℕ) (right : Bool) : Prop :=
  VisitArc p l r ∧ ∀ t, l < t → t < r →
    if right then p l < p t else p t < p l

private theorem sign_persists_right
    (p : ℕ → ℤ) (motion : UnitWalk p) {l r : ℕ} (arc : VisitArc p l r)
    (starts : p l < p (l+1)) :
    ∀ s : ℕ, l+s+1 < r → p l < p (l+s+1) := by
  intro s
  induction s with
  | zero => exact fun _ => starts
  | succ s ih =>
    intro within
    have before : l+s+1 < r := by omega
    have positive := ih before
    have next := (motion (l+s+1)).1
    have ind : l+(s+1)+1 = (l+s+1)+1 := by omega
    rw [ind] at within ⊢
    have unequal := arc.2.2 (l+s+1+1) (by omega) within
    omega

private theorem sign_persists_left
    (p : ℕ → ℤ) (motion : UnitWalk p) {l r : ℕ} (arc : VisitArc p l r)
    (starts : p (l+1) < p l) :
    ∀ s : ℕ, l+s+1 < r → p (l+s+1) < p l := by
  intro s
  induction s with
  | zero => exact fun _ => starts
  | succ s ih =>
    intro within
    have before : l+s+1 < r := by omega
    have negative := ih before
    have next := (motion (l+s+1)).2
    have ind : l+(s+1)+1 = (l+s+1)+1 := by omega
    rw [ind] at within ⊢
    have unequal := arc.2.2 (l+s+1+1) (by omega) within
    omega

theorem visit_arc_on_page
    (p : ℕ → ℤ) (motion : UnitWalk p) {l r : ℕ} (arc : VisitArc p l r) :
    ∃ right, OnPage p l r right := by
  by_cases immediate : l + 1 = r
  · exact ⟨true, arc, fun t after before => by omega⟩
  · have interior : l+1 < r := by have := arc.1; omega
    have unequal := arc.2.2 (l+1) (by omega) interior
    by_cases starts : p l < p (l+1)
    · refine ⟨true, arc, ?_⟩
      intro t after before
      have h : l+(t-l-1)+1 = t := by omega
      rw [← h] at before ⊢
      exact sign_persists_right p motion arc starts (t-l-1) before
    · refine ⟨false, arc, ?_⟩
      intro t after before
      have h : l+(t-l-1)+1 = t := by omega
      rw [← h] at before ⊢
      exact sign_persists_left p motion arc (by omega) (t-l-1) before

/-- Same-direction consecutive-visit arcs cannot strictly interleave. -/
theorem same_page_not_crossing
    (p : ℕ → ℤ) {a b c d : ℕ} (right : Bool)
    (first : OnPage p a c right) (second : OnPage p b d right)
    (ab : a < b) (bc : b < c) (cd : c < d) : False := by
  have one := first.2 b ab bc
  have two := second.2 c bc cd
  rw [← first.1.2.1] at two
  cases right <;> simp_all <;> omega

/-- Assign a page solely from the first step of the excursion. Equal
first-step positions can only occur for an immediate return. -/
theorem page_from_first_step
    (p : ℕ → ℤ) (motion : UnitWalk p) {l r : ℕ} (arc : VisitArc p l r) :
    OnPage p l r (decide (p l ≤ p (l+1))) := by
  obtain ⟨right, h⟩ := visit_arc_on_page p motion arc
  by_cases immediate : l + 1 = r
  · refine ⟨arc, ?_⟩
    intro t after before
    omega
  · have interior : l+1 < r := by have := arc.1; omega
    have sign := h.2 (l+1) (by omega) interior
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at sign
      rw [decide_eq_false (by omega)]
      exact h
    · simp only [↓reduceIte] at sign
      rw [decide_eq_true (by omega)]
      exact h

/-- One chronological ordering supports two pages per independent head. -/
theorem given_head_pages
    {Tape : Type*} (p : Tape → ℕ → ℤ) (motion : ∀ tape, UnitWalk (p tape)) :
    ∃ page : Tape → ℕ → Bool,
      ∀ tape a b c d,
        VisitArc (p tape) a c → VisitArc (p tape) b d →
        a < b → b < c → c < d → page tape a ≠ page tape b := by
  refine ⟨fun tape l => decide (p tape l ≤ p tape (l+1)), ?_⟩
  intro tape a b c d first second ab bc cd same
  have h₁ := page_from_first_step (p tape) (motion tape) first
  have h₂ := page_from_first_step (p tape) (motion tape) second
  change decide (p tape a ≤ p tape (a+1)) = decide (p tape b ≤ p tape (b+1)) at same
  rw [← same] at h₂
  exact same_page_not_crossing (p tape) _ h₁ h₂ ab bc cd

/-- Number the cells of each sweep alternately left-to-right and
right-to-left. There is one stationary tick at a reversal. -/
def sweepTime (width row column : ℕ) : ℕ :=
  width*row + if row % 2 = 0 then column else width-1-column

def sweepHead (width t : ℕ) : ℤ :=
  if t/width % 2 = 0 then (t%width : ℕ) else (width : ℤ)-1-(t%width : ℕ)

theorem sweepTime_div (width row column : ℕ) (fits : column < width) :
    sweepTime width row column / width = row := by
  have positive : 0 < width := by omega
  have inside : (if row % 2 = 0 then column else width-1-column) < width := by
    split <;> omega
  rw [sweepTime, Nat.mul_add_div positive, Nat.div_eq_of_lt inside, Nat.add_zero]

theorem sweepHead_at (width row column : ℕ) (fits : column < width) :
    sweepHead width (sweepTime width row column) = column := by
  rw [sweepHead, sweepTime_div width row column fits]
  rw [sweepTime, Nat.mul_add_mod]
  split
  · rw [Nat.mod_eq_of_lt fits]
  · have inside : width-1-column < width := by omega
    rw [Nat.mod_eq_of_lt inside]
    omega

private theorem sweepTime_unique (width row column t : ℕ) (fits : column < width)
    (onRow : t/width = row) (atColumn : sweepHead width t = column) :
    t = sweepTime width row column := by
  have modBound : t % width < width := Nat.mod_lt t (by omega)
  have decomposition : width * row + t % width = t := by
    simpa only [onRow] using Nat.div_add_mod t width
  rw [sweepHead, onRow] at atColumn
  unfold sweepTime
  split <;> simp_all <;> omega

theorem sweepTime_grid_injective (width r c u v : ℕ) (hc : c < width) (hv : v < width)
    (sameTime : sweepTime width r c = sweepTime width u v) :
    r = u ∧ c = v := by
  constructor
  · have divided := congrArg (· / width) sameTime
    simpa only [sweepTime_div width r c hc, sweepTime_div width u v hv] using divided
  · have cells := congrArg (sweepHead width) sameTime
    rw [sweepHead_at width r c hc, sweepHead_at width u v hv] at cells
    exact_mod_cast cells

theorem sweep_horizontal_edge (width row column : ℕ) (fits : column+1 < width) :
    sweepTime width row (column+1) = sweepTime width row column + 1 ∨
      sweepTime width row column = sweepTime width row (column+1) + 1 := by
  by_cases increasing : row % 2 = 0 <;> simp [sweepTime, increasing] <;> omega

theorem sweep_vertical_edge (width row column : ℕ) (fits : column < width) :
    VisitArc (sweepHead width) (sweepTime width row column) (sweepTime width (row+1) column) := by
  have rowA := sweepTime_div width row column fits
  have rowB := sweepTime_div width (row+1) column fits
  have strict : sweepTime width row column < sweepTime width (row+1) column := by
    by_contra! reversed
    have contrad := Nat.div_le_div_right (c := width) reversed
    rw [rowA, rowB] at contrad
    omega
  have colA := sweepHead_at width row column fits
  have colB := sweepHead_at width (row+1) column fits
  refine ⟨strict, colA.trans colB.symm, ?_⟩
  intro t after before equalSite
  have colAt : sweepHead width t = column := equalSite.trans colA
  have lo := Nat.div_le_div_right (c := width) after.le
  have hi := Nat.div_le_div_right (c := width) before.le
  rw [rowA] at lo
  rw [rowB] at hi
  by_cases rowSame : t/width = row
  · have eq := sweepTime_unique width row column t fits rowSame colAt
    omega
  · have rowNext : t/width = row+1 := by omega
    have eq := sweepTime_unique width (row+1) column t fits rowNext colAt
    omega

theorem sweepHead_unit (width : ℕ) (positive : 0 < width) : UnitWalk (sweepHead width) := by
  intro t
  let row := t/width
  let slot := t%width
  have valid : slot < width := Nat.mod_lt t positive
  have decomposition : width * row + slot = t := Nat.div_add_mod t width
  have nextTick : t+1 = width * row + (slot+1) := by omega
  by_cases interior : slot+1 < width
  · have qNext : (t+1)/width = row := by
      rw [nextTick, Nat.mul_add_div positive, Nat.div_eq_of_lt interior, Nat.add_zero]
    have rNext : (t+1)%width = slot+1 := by
      rw [nextTick, Nat.mul_add_mod, Nat.mod_eq_of_lt interior]
    rw [sweepHead, sweepHead, qNext, rNext]
    change (if row % 2 = 0 then (slot : ℤ) else (width : ℤ)-1-slot) - 1 ≤
      (if row % 2 = 0 then (↑(slot+1) : ℤ) else (width : ℤ)-1-↑(slot+1)) ∧
      (if row % 2 = 0 then (↑(slot+1) : ℤ) else (width : ℤ)-1-↑(slot+1)) ≤
      (if row % 2 = 0 then (slot : ℤ) else (width : ℤ)-1-slot) + 1
    by_cases parity : row % 2 = 0 <;> simp [parity] <;> omega
  · have last : slot+1 = width := by omega
    have nextRow : t+1 = width * (row+1) := by rw [nextTick, last, Nat.mul_succ]
    have qNext : (t+1)/width = row+1 := by
      rw [nextRow, Nat.mul_div_cancel_left _ positive]
    have rNext : (t+1)%width = 0 := by rw [nextRow, Nat.mul_mod_right]
    rw [sweepHead, sweepHead, qNext, rNext]
    change (if row % 2 = 0 then (slot : ℤ) else (width : ℤ)-1-slot) - 1 ≤
      (if (row+1) % 2 = 0 then (0 : ℤ) else (width : ℤ)-1-0) ∧
      (if (row+1) % 2 = 0 then (0 : ℤ) else (width : ℤ)-1-0) ≤
      (if row % 2 = 0 then (slot : ℤ) else (width : ℤ)-1-slot) + 1
    by_cases parity : row % 2 = 0
    · have flip : (row+1) % 2 ≠ 0 := by omega
      simp [parity, flip]
      omega
    · have flip : (row+1) % 2 = 0 := by omega
      simp [parity, flip]
      omega

/-- A finite noncrossing matching on chronological vertices. -/
structure ArcMatching (arcs : Finset (ℕ × ℕ)) : Prop where
  forward : ∀ e ∈ arcs, e.1 < e.2
  separate : ∀ a ∈ arcs, ∀ b ∈ arcs, a ≠ b →
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2
  planar : ∀ a ∈ arcs, ∀ b ∈ arcs,
    a.1 < b.1 → b.1 < a.2 → a.2 < b.2 → False

def activeArcs (arcs : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) :=
  arcs.filter fun e => e.1 < t ∧ t < e.2

def arcDepth (arcs : Finset (ℕ × ℕ)) (t : ℕ) : ℤ := (activeArcs arcs t).card

private theorem enters_at (arcs : Finset (ℕ × ℕ)) (t : ℕ) {e : ℕ × ℕ}
    (h : e ∈ activeArcs arcs (t+1) \ activeArcs arcs t) : e ∈ arcs ∧ e.1 = t := by
  obtain ⟨new, absent⟩ := Finset.mem_sdiff.mp h
  obtain ⟨member, lower, upper⟩ := Finset.mem_filter.mp new
  refine ⟨member, ?_⟩
  by_contra! unequal
  apply absent
  exact Finset.mem_filter.mpr ⟨member, by omega, by omega⟩

private theorem exits_at (arcs : Finset (ℕ × ℕ)) (t : ℕ) {e : ℕ × ℕ}
    (h : e ∈ activeArcs arcs t \ activeArcs arcs (t+1)) : e ∈ arcs ∧ e.2 = t+1 := by
  obtain ⟨old, absent⟩ := Finset.mem_sdiff.mp h
  obtain ⟨member, lower, upper⟩ := Finset.mem_filter.mp old
  refine ⟨member, ?_⟩
  by_contra! unequal
  apply absent
  exact Finset.mem_filter.mpr ⟨member, by omega, by omega⟩

theorem arcDepth_unit {arcs : Finset (ℕ × ℕ)} (matching : ArcMatching arcs) :
    UnitWalk (arcDepth arcs) := by
  intro t
  let old := activeArcs arcs t
  let next := activeArcs arcs (t+1)
  have atMostOneEnter : (next \ old).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨am, ae⟩ := enters_at arcs t ha
    obtain ⟨bm, be⟩ := enters_at arcs t hb
    exact Decidable.byContradiction (fun ne => (matching.separate a am b bm ne).1 (ae.trans be.symm))
  have atMostOneExit : (old \ next).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨am, ae⟩ := exits_at arcs t ha
    obtain ⟨bm, be⟩ := exits_at arcs t hb
    exact Decidable.byContradiction (fun ne => (matching.separate a am b bm ne).2.2.2 (ae.trans be.symm))
  have addOld := Finset.card_sdiff_add_card_inter old next
  have addNext := Finset.card_sdiff_add_card_inter next old
  rw [Finset.inter_comm next old] at addNext
  change (old.card : ℤ)-1 ≤ next.card ∧ (next.card : ℤ) ≤ (old.card : ℤ)+1
  omega

private theorem endpoints_same_ancestors {arcs : Finset (ℕ × ℕ)}
    (matching : ArcMatching arcs) {e : ℕ × ℕ} (member : e ∈ arcs) :
    activeArcs arcs e.1 = activeArcs arcs e.2 := by
  have edgeOrder := matching.forward e member
  ext a
  simp only [activeArcs, Finset.mem_filter]
  constructor
  · rintro ⟨belongs, left, bound⟩
    have different : a ≠ e := by
      intro h
      rw [h] at left
      omega
    have noEqual := (matching.separate a belongs e member different).2.2.2
    have right : e.2 < a.2 := by
      by_contra! weak
      exact matching.planar a belongs e member left bound (by omega)
    exact ⟨belongs, by omega, right⟩
  · rintro ⟨belongs, bound, right⟩
    have different : a ≠ e := by
      intro h
      rw [h] at right
      omega
    have noEqual := (matching.separate a belongs e member different).1
    have left : a.1 < e.1 := by
      by_contra! weak
      exact matching.planar e member a belongs (by omega) bound right
    exact ⟨belongs, left, by omega⟩

/-- Nesting depth realizes each matched pair as an actual rightward
consecutive-visit arc. No extra chronological ticks are inserted. -/
theorem arcDepth_realizes_matching {arcs : Finset (ℕ × ℕ)}
    (matching : ArcMatching arcs) {e : ℕ × ℕ} (member : e ∈ arcs) :
    OnPage (arcDepth arcs) e.1 e.2 true := by
  have edgeOrder := matching.forward e member
  have endpoints := endpoints_same_ancestors matching member
  have same : arcDepth arcs e.1 = arcDepth arcs e.2 := by simp only [arcDepth, endpoints]
  have deeper (t : ℕ) (after : e.1 < t) (before : t < e.2) :
      arcDepth arcs e.1 < arcDepth arcs t := by
    have outside : e ∉ activeArcs arcs e.1 := by simp [activeArcs]
    have included : insert e (activeArcs arcs e.1) ⊆ activeArcs arcs t := by
      intro a inInsert
      rcases Finset.mem_insert.mp inInsert with h | pre
      · subst a
        exact Finset.mem_filter.mpr ⟨member, after, before⟩
      · have post : a ∈ activeArcs arcs e.2 := endpoints ▸ pre
        obtain ⟨belongs, low, _⟩ := Finset.mem_filter.mp pre
        obtain ⟨_, _, high⟩ := Finset.mem_filter.mp post
        exact Finset.mem_filter.mpr ⟨belongs, by omega, by omega⟩
    have count := Finset.card_le_card included
    rw [Finset.card_insert_of_notMem outside] at count
    unfold arcDepth
    omega
  exact ⟨⟨edgeOrder, same, fun t l r => ne_of_gt (deeper t l r)⟩,
    fun t l r => by simpa using deeper t l r⟩

/-- Realize several noncrossing matchings using independent work heads,
without expanding the shared chronological order. -/
theorem realizable_matching_pages {Tape : Type*} (arcs : Tape → Finset (ℕ × ℕ))
    (matching : ∀ tape, ArcMatching (arcs tape)) :
    ∃ p : Tape → ℕ → ℤ, (∀ tape, UnitWalk (p tape)) ∧
      ∀ tape e, e ∈ arcs tape → OnPage (p tape) e.1 e.2 true :=
  ⟨fun tape => arcDepth (arcs tape), fun tape => arcDepth_unit (matching tape),
    fun tape _ member => arcDepth_realizes_matching (matching tape) member⟩

end PvsNP.VisitArcPages

theorem solution (arcs : Finset (ℕ × ℕ))
    (forward : ∀ e ∈ arcs, e.1 < e.2)
    (distinct : ∀ a ∈ arcs, ∀ b ∈ arcs, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (noncrossing : ∀ a ∈ arcs, ∀ b ∈ arcs,
      a.1 < b.1 → b.1 < a.2 → a.2 < b.2 → False) :
    ∃ p : ℕ → ℤ, (∀ t, p t - 1 ≤ p (t+1) ∧ p (t+1) ≤ p t + 1) ∧
      ∀ e ∈ arcs, p e.1 = p e.2 ∧ ∀ t, e.1 < t → t < e.2 → p e.1 < p t := by
  let family : Unit → Finset (ℕ × ℕ) := fun _ => arcs
  obtain ⟨position, motion, contained⟩ :=
    PvsNP.VisitArcPages.realizable_matching_pages family
      (fun _ => ⟨forward, distinct, noncrossing⟩)
  refine ⟨position (), motion (), ?_⟩
  intro e he
  have excursion := contained () e he
  exact ⟨excursion.1.2.1, excursion.2⟩
