-- Prove2me | solution 1 for Prove2MeAndrasfai.weighted_bipartification
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:43:33.757731+00:00
-- url     : https://prove2.me/submissions/b849440b-f076-4062-812f-2ef7467c2baa

import Definitions.hex_bf.hex_15.Def_Prove2MeAndrasfai

open Prove2MeAndrasfai Finset
open scoped BigOperators

namespace CircularCuts
noncomputable section
open Classical

variable {V : Type} [Fintype V]

private def first (a : V → ℝ) (r : V → ℕ) (i : ℕ) :=
  ∑ v, if r v < i then a v else 0

private def small (a : V → ℝ) (r : V → ℕ) (i : ℕ) :=
  min (first a r i) ((∑ v, a v) - first a r i)

-- Twice the area under the function t ↦ min(t, d - t) up to x.
private def area (d x : ℝ) := if x ≤ d / 2 then x^2 else d^2 / 2 - (d - x)^2

private lemma trapezoid (d x y : ℝ) (h : x ≤ y) :
    (y - x) * (min x (d - x) + min y (d - y)) ≤ area d y - area d x := by
  unfold area
  by_cases hx : x ≤ d / 2
  · rw [if_pos hx, min_eq_left (show x ≤ d - x by linarith)]
    by_cases hy : y ≤ d / 2
    · rw [if_pos hy, min_eq_left (show y ≤ d - y by linarith)]
      exact le_of_eq (by ring)
    · rw [if_neg hy, min_eq_right (show d - y ≤ y by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ d / 2 - x by linarith) (show 0 ≤ y - d / 2 by linarith)]
  · have hy : ¬ y ≤ d / 2 := by linarith
    rw [if_neg hx, if_neg hy, min_eq_right (show d - x ≤ x by linarith),
      min_eq_right (show d - y ≤ y by linarith)]
    exact le_of_eq (by ring)

private lemma smaller_sides (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) (r : V → ℕ)
    (n : ℕ) (hr : ∀ v, r v < n) :
    ∑ p, a p * (small a r (r p) + small a r (r p + 1)) ≤ (∑ v, a v)^2 / 2 := by
  let d := ∑ v, a v
  let g := fun i => small a r i + small a r (i+1)
  have hd : 0 ≤ d := sum_nonneg fun i _ => ha i
  have step (i : ℕ) : first a r (i+1) - first a r i = ∑ p, if r p = i then a p else 0 := by
    unfold first
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> first | omega | simp
  have total (m : ℕ) :
      ∑ i ∈ range m, (∑ p, if r p = i then a p else 0) * g i ≤ area d (first a r m) := by
    induction m with
    | zero => simp [first, area, show 0 ≤ d / 2 by positivity]
    | succ m ih =>
      rw [sum_range_succ, ← step]
      have h : first a r m ≤ first a r (m+1) := by
        rw [← sub_nonneg, step]
        exact sum_nonneg fun p _ => by split <;> simp [ha]
      exact (add_le_add ih (trapezoid d _ _ h)).trans_eq (by ring)
  have hlast : first a r n = d := by simp [first, d, hr]
  have harea : area d d = d^2 / 2 := by
    unfold area
    split
    · have : d = 0 := by linarith
      simp [this]
    · ring
  have ht := total n
  rw [hlast, harea] at ht
  refine le_trans (le_of_eq ?_) ht
  simp only [sum_mul]
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro p _
  simp [ite_mul, hr, g]

variable {k : ℕ}
private abbrev Site (k : ℕ) := Fin (3*k-1)

private def dist (a b : Site k) :=
  if a.val ≤ b.val then b.val - a.val else b.val + (3*k-1) - a.val

private def link (a b : Site k) := k ≤ dist a b ∧ dist a b < 2*k

private lemma of_template (hk : 0 < k) {a b : Site k} (h : templateAdj k a b) : link a b := by
  have he : (b.val + (3*k-1) - a.val) % (3*k-1) = dist a b := by
    unfold dist
    split
    · rw [show b.val + (3*k-1) - a.val = b.val - a.val + (3*k-1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [templateAdj, he] at h
  unfold link
  omega

private lemma link_symm {a b : Site k} (h : link a b) : link b a := by
  unfold link dist at *
  split_ifs at * <;> omega

private def before (p : Site k) (j : ℕ) (v : Site k) : Bool :=
  decide (k ≤ dist p v ∨ dist p v < j)

set_option maxHeartbeats 1000000 in
private lemma common {u p v : Site k} (hp : link u p) (hv : link u v) {j : ℕ} (hj : j ≤ 1) :
    ¬link v p ∧ (before p j v = true ↔ dist u v < dist u p + j) := by
  unfold before
  rw [decide_eq_true_eq]
  unfold link dist at *
  split_ifs at * <;> omega

set_option maxHeartbeats 1000000 in
private lemma fixed {u p v : Site k} (hp : ¬link u p) (hq : ¬link v p) (hv : link u v)
    {j : ℕ} (hj : j ≤ 1) : before p j u ≠ before p j v := by
  intro h
  have hh := congrArg (fun b => b = true) h
  simp only [before, decide_eq_true_eq, eq_iff_iff] at hh
  unfold link at hp hq hv
  unfold dist at hp hq hv hh
  split_ifs at * <;> omega

variable (f : V → Site k) (w : V → ℝ)

private def row (u v : V) := if link (f u) (f v) then w v else 0
private def deg (u : V) := ∑ v, row f w u v
private def rank (u v : V) := dist (f u) (f v)
private def side (u p : V) (j : ℕ) := small (row f w u) (rank f u) (rank f u p + j)
private def col (p : V) (j : ℕ) (u : V) : Bool :=
  if link (f u) (f p) then
    let x := first (row f w u) (rank f u) (rank f u p + j)
    decide (x ≤ deg f w u - x)
  else before (f p) j (f u)

private lemma pay (u p : V) (j : ℕ) (hj : j ≤ 1) (hp : link (f u) (f p)) :
    (∑ v, if col f w p j u = col f w p j v then row f w u v else 0) = side f w u p j := by
  let i := rank f u p + j
  let x := first (row f w u) (rank f u) i
  have hc : col f w p j u = decide (x ≤ deg f w u - x) := by simp [col, hp, x, i]
  have hv (v : V) (h : link (f u) (f v)) : col f w p j v = true ↔ rank f u v < i := by
    obtain ⟨hn, he⟩ := common hp h hj
    rw [col, if_neg hn]
    exact he
  change _ = min x (deg f w u - x)
  by_cases hx : x ≤ deg f w u - x
  · rw [min_eq_left hx]
    change _ = ∑ v, if rank f u v < i then row f w u v else 0
    apply sum_congr rfl
    intro v _
    by_cases h : link (f u) (f v)
    · simp only [hc, decide_eq_true hx, eq_comm (a := true), hv v h]
    · simp [row, h]
  · rw [min_eq_right (le_of_not_ge hx)]
    change _ = (∑ v, row f w u v) - ∑ v, if rank f u v < i then row f w u v else 0
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : link (f u) (f v)
    · rw [hc, decide_eq_false hx]
      by_cases ht : rank f u v < i
      · simp [(hv v h).mpr ht, ht]
      · have hvf : col f w p j v = false := Bool.eq_false_iff.mpr (mt (hv v h).mp ht)
        simp [hvf, ht]
    · simp [row, h]

variable (G : SimpleGraph V) (hw : ∀ v, 0 ≤ w v)
    (hf : ∀ ⦃u v⦄, G.Adj u v → link (f u) (f v))

include hw hf in
private lemma charge (c : V → Bool) (b : V → V → ℝ)
    (he : ∀ u v, link (f u) (f v) →
      (if c u = c v then w u*w v else 0) ≤ b u v + b v u)
    (hz : ∀ u v, ¬link (f u) (f v) → b u v = 0) :
    monochromaticWeight G w c ≤ ∑ u, ∑ v, b u v := by
  unfold monochromaticWeight
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_two]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases h : link (f u) (f v)
  · refine le_trans ?_ (he u v h)
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact mul_nonneg (hw u) (hw v) | tauto
  · have hn : ¬G.Adj u v := fun e => h (hf e)
    simp [hn, hz u v h, hz v u (mt link_symm h)]

private def cutBound (p : V) (j : ℕ) :=
  ∑ u, w u * (if link (f u) (f p) then side f w u p j else 0)

include hw hf in
private lemma pivot (p : V) (j : ℕ) (hj : j ≤ 1) :
    monochromaticWeight G w (col f w p j) ≤ cutBound f w p j := by
  let c := col f w p j
  let b := fun u v => if link (f u) (f p) then
    w u * (if c u = c v then row f w u v else 0) else 0
  refine (charge f w G hw hf c b ?_ ?_).trans_eq ?_
  · intro u v h
    have hs := link_symm h
    by_cases hp : link (f u) (f p)
    · have hq := (common hp h hj).1
      simp [b, hp, hq, row, h, mul_ite]
    by_cases hq : link (f v) (f p)
    · simp [b, hp, hq, row, hs, mul_ite, mul_comm (w v), eq_comm (a := c v)]
    have hn : c u ≠ c v := by simpa [c, col, hp, hq] using fixed hp hq h hj
    simp [b, hp, hq, hn]
  · intro u v h
    simp [b, row, h]
  · apply sum_congr rfl
    intro u _
    by_cases hp : link (f u) (f p)
    · simp only [b, if_pos hp, ← mul_sum, c, pay f w u p j hj hp]
    · simp [b, hp]

private def hood (p u : V) := decide (link (f u) (f p))
private def hoodBound (p : V) :=
  ∑ u, w u * ((1/2 - (if link (f u) (f p) then 1 else 0)) * deg f w u)

include hw hf in
private lemma neighborhood (p : V) : monochromaticWeight G w (hood f p) ≤ hoodBound f w p := by
  let b := fun u v => w u * ((1/2 - (if link (f u) (f p) then 1 else 0)) * row f w u v)
  refine (charge f w G hw hf (hood f p) b ?_ ?_).trans_eq ?_
  · intro u v h
    have hs := link_symm h
    by_cases hp : link (f u) (f p)
    · have hq := (common hp h (j := 0) (by decide)).1
      simp [b, hood, hp, hq, row, h, hs]
      exact le_of_eq (by ring)
    by_cases hq : link (f v) (f p) <;> simp [b, hood, hp, hq, row, h, hs] <;>
      exact le_of_eq (by ring)
  · intro u v h
    simp [b, row, h]
  · simp only [hoodBound, b, deg, mul_sum]

private lemma pivot_average (u : V) (hw : ∀ v, 0 ≤ w v) :
    ∑ p, row f w u p * (side f w u p 0 + side f w u p 1) ≤ (deg f w u)^2 / 2 := by
  apply smaller_sides (row f w u) _ (rank f u) (3*k-1)
  · intro v
    unfold rank dist
    split <;> omega
  · intro v
    unfold row
    split <;> simp [hw]

private lemma combined (hw : ∀ v, 0 ≤ w v) :
    (∑ p, w p * (3 * (cutBound f w p 0 + cutBound f w p 1) + 4 * hoodBound f w p)) ≤
      (∑ p, w p) * (10 * (∑ p, w p)^2 / 25) := by
  let N := ∑ p, w p
  unfold cutBound hoodBound
  simp only [mul_sum, ← sum_add_distrib]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun u _ => ?_
  let d := deg f w u
  calc
    _ = w u * (3 * (∑ p, row f w u p * (side f w u p 0 + side f w u p 1)) +
        4 * ((N / 2 - d) * d)) := by
      have hnd : N / 2 - d = ∑ p, (w p / 2 - row f w u p) := by
        simp only [sum_sub_distrib, ← sum_div, d, deg, N]
      rw [hnd]
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      unfold row
      dsimp [d]
      split <;> ring
    _ ≤ w u * (10 * N^2 / 25) := by
      apply mul_le_mul_of_nonneg_left _ (hw u)
      have ha := pivot_average f w u hw
      change _ ≤ d^2 / 2 at ha
      linarith only [ha, sq_nonneg (5*d - 2*N)]

end
end CircularCuts

open CircularCuts

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 0 < k) (f : V → Fin (3*k-1))
    (hf : ∀ ⦃u v⦄, G.Adj u v → templateAdj k (f u) (f v))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ color : V → Bool, (monochromaticWeight G w color) ≤ (∑ v, w v)^2 / 25 := by
  classical
  have hlink : ∀ ⦃u v⦄, G.Adj u v → link (f u) (f v) := fun _ _ e => of_template hk (hf e)
  by_cases hp : ∃ p, 0 < w p
  · obtain ⟨q, hq⟩ := hp
    by_contra! h
    have hbad (p : V) : 10 * (∑ v, w v)^2 / 25 <
        3 * (cutBound f w p 0 + cutBound f w p 1) + 4 * hoodBound f w p := by
      have h₀ := (h _).trans_le (pivot f w G hw hlink p 0 (by decide))
      have h₁ := (h _).trans_le (pivot f w G hw hlink p 1 (by decide))
      have h₂ := (h _).trans_le (neighborhood f w G hw hlink p)
      linarith only [h₀, h₁, h₂]
    apply (not_lt_of_ge (combined f w hw))
    rw [sum_mul]
    exact sum_lt_sum (fun p _ => mul_le_mul_of_nonneg_left (hbad p).le (hw p))
      ⟨q, mem_univ _, mul_lt_mul_of_pos_left (hbad q) hq⟩
  · push Not at hp
    have hz : ∀ p, w p = 0 := fun p => le_antisymm (hp p) (hw p)
    exact ⟨fun _ => false, by simp [monochromaticWeight, hz]⟩
