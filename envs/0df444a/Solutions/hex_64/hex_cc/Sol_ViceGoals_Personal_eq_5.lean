-- Prove2me | solution 1 for ViceGoals.Personal.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:20.407019+00:00
-- url     : https://prove2.me/submissions/4fefbcda-403e-40a3-b705-e759dd9d4bfc

import Mathlib
import Definitions.hex_b1.hex_bc.Def_ViceGoals_Personal_Model

open ViceGoals.Personal

private theorem opt_of_penalty_bound (m : Params) (G p q x : ℝ)
    (hx : 0 ≤ x)
    (hb : ∀ y : ℝ, 0 ≤ y →
      penalty m G x + (m.v - p - m.beta * m.h - x) * (y - x) ≤ penalty m G y) :
    IsOptQty m G p q ↔ q = x := by
  have strict (y : ℝ) (hy : 0 ≤ y) (hne : y ≠ x) : U4 m G p y < U4 m G p x := by
    unfold U4 U4B
    linarith only [hb y hy, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  constructor
  · intro hq
    by_contra hne
    exact (strict q hq.1 hne).not_ge (hq.2 x hx)
  · rintro rfl
    refine ⟨hx, fun y hy => ?_⟩
    rcases eq_or_ne y q with rfl | hne
    · exact le_rfl
    · exact (strict y hy hne).le

private theorem penalty_tangent (m : Params) (hl : 0 < m.lam) (G x y : ℝ)
    (hx : G ≤ x) :
    penalty m G x + 2 * m.lam * (x - G) * (y - x) ≤ penalty m G y := by
  have hval : penalty m G x = m.lam * (x - G) ^ 2 := by
    rcases hx.eq_or_lt with h | h
    · simp [penalty, h]
    · simp [penalty, h]
  rw [hval]
  unfold penalty
  split_ifs with hy
  · linarith only [mul_nonneg hl.le (sq_nonneg (y - x))]
  · have hprod := mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hx))
      (sub_nonneg.mpr (le_of_not_gt hy))
    linarith only [hprod, mul_nonneg hl.le (sq_nonneg (x - G))]

theorem solution (m : Params) (hm : m.Standing) (G p q : ℝ)
    (hG : 0 ≤ G) (hp : 0 ≤ p) :
    IsOptQty m G p q ↔
      q = if p ≤ m.v - m.beta * m.h then
        (if G ≤ m.v - p - m.beta * m.h then
          (m.v - p - m.beta * m.h + 2 * G * m.lam) / (1 + 2 * m.lam)
         else m.v - p - m.beta * m.h)
      else 0 := by
  have hl : 0 < m.lam := hm.2.2.2.2
  have hpen (y : ℝ) : 0 ≤ penalty m G y := by
    unfold penalty
    split_ifs
    · exact mul_nonneg hl.le (sq_nonneg _)
    · exact le_rfl
  split_ifs with hprice hgoal
  · let x := (m.v - p - m.beta * m.h + 2 * G * m.lam) / (1 + 2 * m.lam)
    have hd : 0 < 1 + 2 * m.lam := by positivity
    have hx : G ≤ x := by
      apply (le_div_iff₀ hd).2
      linarith only [hgoal]
    have hs : m.v - p - m.beta * m.h - x = 2 * m.lam * (x - G) := by
      have he : x * (1 + 2 * m.lam) = m.v - p - m.beta * m.h + 2 * G * m.lam :=
        div_mul_cancel₀ _ hd.ne'
      linarith only [he]
    refine opt_of_penalty_bound m G p q x (hG.trans hx) ?_
    intro y _
    rw [hs]
    exact penalty_tangent m hl G x y hx
  · refine opt_of_penalty_bound m G p q _ (by linarith only [hprice]) ?_
    intro y _
    have hz : penalty m G (m.v - p - m.beta * m.h) = 0 :=
      if_neg (not_lt.mpr (le_of_not_ge hgoal))
    simpa only [hz, sub_self, zero_mul, add_zero] using hpen y
  · refine opt_of_penalty_bound m G p q 0 le_rfl ?_
    intro y hy
    have hz : penalty m G 0 = 0 := if_neg (not_lt.mpr hG)
    rw [hz, zero_add, sub_zero, sub_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hprice]) hy).trans (hpen y)
