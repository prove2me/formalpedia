-- Prove2me | solution 1 for MarkovScattering.MollerSoft.pencil_roots
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:33:39.110829+00:00
-- url     : https://prove2.me/submissions/c5a60b66-b376-4eda-9a10-dc6ff8b71c0d

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution
    (k s : ℝ) (hk : 0 < k) (hk1 : k < 1) (hs : 0 < s) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ lo * hi = 1 ∧
      ∀ t : ℝ, (1-t) * ((1-k)*(1-t)^2 - k^2*s^2*t) = 0 ↔
        t = lo ∨ t = 1 ∨ t = hi := by
  let c := 1 + k^2*s^2/(2*(1-k))
  have hden : 0 < 1-k := by linarith
  have hc : 1 < c := by
    have h : 0 < k^2*s^2/(2*(1-k)) := by positivity
    exact lt_add_of_pos_right _ h
  let d := Real.sqrt (c^2-1)
  have hd : 0 < d := Real.sqrt_pos.2 (by nlinarith)
  have hsq : d^2 = c^2-1 := Real.sq_sqrt (by nlinarith)
  have hsum : (1-k)*(2*c) = 2*(1-k)+k^2*s^2 := by
    dsimp [c]
    field_simp
  have hprod : (c-d)*(c+d) = 1 := by nlinarith
  have hhi : 1 < c+d := by linarith
  have hlo : 0 < c-d := pos_of_mul_pos_left (hprod.symm ▸ zero_lt_one) (by linarith : 0 ≤ c+d)
  have hlo1 : c-d < 1 := by nlinarith [mul_pos hlo (show 0 < c+d-1 by linarith)]
  refine ⟨c-d,c+d,hlo,hlo1,hhi,hprod,?_⟩
  intro t
  have hfac : (1-k)*(1-t)^2-k^2*s^2*t = (1-k)*(t-(c-d))*(t-(c+d)) := by
    linear_combination t * hsum + (1-k) * hsq
  rw [hfac]
  simp only [mul_eq_zero, sub_eq_zero]
  have hkne : (1 : ℝ) ≠ k := ne_of_gt hk1
  rw [eq_comm (a := (1 : ℝ)) (b := t)]
  tauto
