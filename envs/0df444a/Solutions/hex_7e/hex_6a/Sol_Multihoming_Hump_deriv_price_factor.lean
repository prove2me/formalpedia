-- Prove2me | solution 1 for Multihoming.Hump.deriv_price_factor
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:19.890386+00:00
-- url     : https://prove2.me/submissions/13eab72a-5d33-46c3-b7fa-d99030d5c44a

import Definitions.hex_f2.hex_eb.Def_Multihoming_Hump_Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false

private theorem price_deriv (t e μ : ℝ) (hne : 2 * t - μ ≠ 0) :
    HasDerivAt (fun x => Multihoming.Thresholds.pM t x e)
      (((t - 2 * μ - e) * (2 * t - μ) + (t - μ) * (μ + e)) / (2 * t - μ) ^ 2) μ := by
  unfold Multihoming.Thresholds.pM
  convert (((hasDerivAt_const μ t).sub (hasDerivAt_id μ)).mul
    ((hasDerivAt_id μ).add_const e)).div
    ((hasDerivAt_const μ (2 * t)).sub (hasDerivAt_id μ)) hne using 1 <;>
    first
    | rfl
    | ((try dsimp) <;> (try field_simp [hne]) <;> ring)

theorem solution (t e μ : ℝ) (ht : 0 < t) (he0 : 0 ≤ e) (hμ : μ < 2 * t) :
    HasDerivAt (fun x => Multihoming.Thresholds.pM t x e)
      ((2 * t + Real.sqrt (t * (2 * t + e)) - μ) *
        (2 * t - Real.sqrt (t * (2 * t + e)) - μ) /
        (2 * t - μ) ^ 2) μ := by
  have hne : 2 * t - μ ≠ 0 := ne_of_gt (sub_pos.mpr hμ)
  have hs : (Real.sqrt (t * (2 * t + e))) ^ 2 = t * (2 * t + e) :=
    Real.sq_sqrt (mul_nonneg (le_of_lt ht) (by linarith))
  convert price_deriv t e μ hne using 1
  congr 1
  nlinarith
