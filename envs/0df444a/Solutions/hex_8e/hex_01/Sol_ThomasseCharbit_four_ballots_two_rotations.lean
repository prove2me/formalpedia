-- Prove2me | solution 1 for ThomasseCharbit.four_ballots_two_rotations
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-01T06:06:23.874789+00:00
-- url     : https://prove2.me/submissions/9bdfabb0-4949-4f74-8c53-bff97648ffc1

import Mathlib

set_option autoImplicit false

namespace TCTwoRotations

/-- At least three of four comparisons hold. -/
def three (p q r s : Prop) : Prop :=
  (p ∧ q ∧ (r ∨ s)) ∨ ((p ∨ q) ∧ r ∧ s)

variable {m : ℕ}

/-- Candidates at or after the cut come first, in increasing order.
Subtracting the cut from these scores gives the ordinary zero-based ranks. -/
def rotated (cut : Fin m) (a : Fin m) : ℕ :=
  if a.val < cut.val then m + a.val else a.val

/-- The first two ballots are the numerical order and its rotation at cut;
the other two ballots are given by rank scores, smaller being better. -/
def win (cut : Fin m) (r s : Fin m → ℕ) (a b : Fin m) : Prop :=
  three (a.val < b.val) (rotated cut a < rotated cut b) (r a < r b) (s a < s b)

noncomputable def incoming (cut : Fin m) (r s : Fin m → ℕ) (v : Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun a => win cut r s a v)

noncomputable def outgoing (cut : Fin m) (r s : Fin m → ℕ) (v : Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter (win cut r s v)

private theorem opposed (cut : Fin m) (r s : Fin m → ℕ) (a b : Fin m)
    (ab : win cut r s a b) : ¬ win cut r s b a := by
  unfold win three at *
  omega

private theorem triangle (cut : Fin m) (r s : Fin m → ℕ) (a b c : Fin m)
    (ab : win cut r s a b) (bc : win cut r s b c) : ¬ win cut r s c a := by
  unfold win three at *
  omega

private theorem undominated (cut : Fin m) (r s : Fin m → ℕ) (v : Fin m)
    (maximal : ∀ x, (outgoing cut r s x).card ≤ (outgoing cut r s v).card) (x : Fin m)
    (h₁ : x.val < v.val) (h₂ : rotated cut x < rotated cut v) (h₃ : r x < r v) :
    ¬ s x < s v := by
  classical
  intro h₄
  have xv : win cut r s x v := Or.inl ⟨h₁, h₂, Or.inl h₃⟩
  have subset : insert v (outgoing cut r s v) ⊆ outgoing cut r s x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa [outgoing] using xv
    · have vz : win cut r s v z := (Finset.mem_filter.mp hz).2
      have xz : win cut r s x z := by unfold win three at *; omega
      simpa [outgoing] using xz
  have outside : v ∉ outgoing cut r s v := by
    simp [outgoing, win, three]
  have bound := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem outside] at bound
  have := maximal x
  omega

private def sameBlock (cut a b : Fin m) : Prop := (a.val < cut.val ↔ b.val < cut.val)

private theorem same_forward (cut : Fin m) (r s : Fin m → ℕ) (a b : Fin m)
    (same : sameBlock cut a b) (ab : win cut r s a b) :
    a.val < b.val ∧ rotated cut a < rotated cut b := by
  unfold sameBlock at same
  unfold win three rotated at ab
  unfold rotated
  split_ifs at * <;> omega

private theorem cross_unanimous (cut : Fin m) (r s : Fin m → ℕ) (a b : Fin m)
    (cross : ¬sameBlock cut a b) (ab : win cut r s a b) : r a < r b ∧ s a < s b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold sameBlock at cross
  unfold win three rotated at ab
  split_ifs at ab <;> omega

/-- For each maximum-outdegree candidate, this key increases along every edge
between its beaters: opposite-block beaters first, then same-block beaters. -/
private theorem key_increases (cut : Fin m) (r s : Fin m → ℕ) (v : Fin m)
    (maximal : ∀ x, (outgoing cut r s x).card ≤ (outgoing cut r s v).card)
    (x y : Fin m) (xv : win cut r s x v) (yv : win cut r s y v) (xy : win cut r s x y) :
    (if (x.val < cut.val ↔ v.val < cut.val) then m + x.val else x.val) <
    (if (y.val < cut.val ↔ v.val < cut.val) then m + y.val else y.val) := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases a : sameBlock cut x v <;> by_cases b : sameBlock cut y v
  · have same : sameBlock cut x y := a.trans b.symm
    have fwd := (same_forward cut r s x y same xy).1
    simp only [sameBlock] at a b
    simp [a, b, fwd]
  · have cross : ¬sameBlock cut x y := fun e => b (e.symm.trans a)
    obtain ⟨rxy,sxy⟩ := cross_unanimous cut r s x y cross xy
    obtain ⟨ryv,syv⟩ := cross_unanimous cut r s y v b yv
    obtain ⟨one,two⟩ := same_forward cut r s x v a xv
    exact False.elim (undominated cut r s v maximal x one two (rxy.trans ryv) (sxy.trans syv))
  · simp only [sameBlock] at a b
    simp only [if_pos b, if_neg a]
    omega
  · have same : sameBlock cut x y := by unfold sameBlock at *; tauto
    have fwd := (same_forward cut r s x y same xy).1
    simp only [sameBlock] at a b
    simpa only [if_neg a, if_neg b] using fwd

/-- In every four-ballot profile with two ballots related by a cyclic shift,
some candidate suffers fewer than one third of the field in three-of-four defeats. -/
theorem exists_low_indegree (cut : Fin m) (r s : Fin m → ℕ) :
    ∃ v, 3 * (incoming cut r s v).card < m := by
  classical
  let : Nonempty (Fin m) := ⟨cut⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun x => (outgoing cut r s x).card)
    Finset.univ_nonempty
  have maximal (x : Fin m) := hv x (Finset.mem_univ x)
  by_contra! allHigh
  have totals : (∑ x, (incoming cut r s x).card) = ∑ x, (outgoing cut r s x).card := by
    simp only [incoming, outgoing, Finset.card_filter]
    rw [Finset.sum_comm]
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ (fun x => (incoming cut r s x).card)
    Finset.univ_nonempty
  let d := (incoming cut r s z).card
  have degree (x : Fin m) : d ≤ (incoming cut r s x).card := hz x (Finset.mem_univ x)
  have maxDegree : d ≤ (outgoing cut r s v).card := by
    by_contra! fail
    have strict := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun x _ => (maximal x).trans_lt (fail.trans_le (degree x)))
    omega
  have nonempty : (incoming cut r s v).Nonempty := by
    apply Finset.card_pos.mp
    have := allHigh v
    have := cut.isLt
    omega
  let key (x : Fin m) := if (x.val < cut.val ↔ v.val < cut.val) then m + x.val else x.val
  obtain ⟨u, hu, first⟩ := Finset.exists_min_image (incoming cut r s v) key nonempty
  have uv : win cut r s u v := (Finset.mem_filter.mp hu).2
  let A := incoming cut r s u
  let B := incoming cut r s v
  let C := outgoing cut r s v
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    have strictly : key w < key u := key_increases cut r s v maximal w u
      (Finset.mem_filter.mp hb).2 uv (Finset.mem_filter.mp ha).2
    exact (first w hb).not_gt strictly
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro w ha hc
    exact triangle cut r s u v w uv (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp ha).2
  have bc : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro w hb hc
    exact opposed cut r s w v (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  have abc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have loop : ¬win cut r s v v := by simp [win, three]
  have outside : v ∉ A ∪ B ∪ C := by
    simpa [A,B,C,incoming,outgoing,loop] using (opposed cut r s u v uv)
  have bound := Finset.card_le_univ (insert v (A ∪ B ∪ C))
  rw [Finset.card_insert_of_notMem outside, Finset.card_union_of_disjoint abc,
    Finset.card_union_of_disjoint ab, Fintype.card_fin] at bound
  have au : d ≤ A.card := degree u
  have bv : d ≤ B.card := degree v
  have cv : d ≤ C.card := maxDegree
  have size : m ≤ 3 * d := allHigh z
  omega

end TCTwoRotations

theorem solution {m : ℕ} (cut : Fin m) (r s : Equiv.Perm (Fin m)) :
    let ballots : List (Fin m → ℕ) := [
      fun x => x.val,
      fun x => if x.val < cut.val then m + x.val else x.val,
      fun x => (r x).val,
      fun x => (s x).val]
    ∃ v : Fin m, 3 * (Finset.univ.filter (fun a : Fin m =>
      3 ≤ ballots.countP (fun rank => decide (rank a < rank v)))).card < m := by
  dsimp only
  classical
  let r' (a : Fin m) := (r a).val
  let s' (a : Fin m) := (s a).val
  obtain ⟨v, hv⟩ := TCTwoRotations.exists_low_indegree cut r' s'
  refine ⟨v, ?_⟩
  let ballots : List (Fin m → ℕ) := [Fin.val, TCTwoRotations.rotated cut, r', s']
  change 3 * (Finset.univ.filter (fun a : Fin m =>
    3 ≤ ballots.countP (fun rank => decide (rank a < rank v)))).card < m
  have members : (Finset.univ.filter (fun a : Fin m =>
      3 ≤ ballots.countP (fun rank => decide (rank a < rank v)))) =
      TCTwoRotations.incoming cut r' s' v := by
    ext a
    simp only [TCTwoRotations.incoming, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h₁ : a.val < v.val <;>
      by_cases h₂ : TCTwoRotations.rotated cut a < TCTwoRotations.rotated cut v <;>
      by_cases h₃ : r' a < r' v <;>
      by_cases h₄ : s' a < s' v <;>
      simp [ballots, TCTwoRotations.win, TCTwoRotations.three, *]
  rwa [members]
