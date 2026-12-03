-- Prove2me | solution 1 for Multihoming.Hump.deriv_profit_factor
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:29.505039+00:00
-- url     : https://prove2.me/submissions/c6bef69e-404c-485c-b3ed-9f0c12f9ff4b

import Definitions.hex_f2.hex_eb.Def_Multihoming_Hump_Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false

open Multihoming.Hump

private theorem profit_deriv (t e μ : ℝ) (hadd : t + μ ≠ 0) (hsub : 2 * t - μ ≠ 0) :
    HasDerivAt (fun x => piM t x e)
      (2 * t * (e + μ) *
        (t ^ 2 * (2 * t - e) + t * (e - 2 * t) * μ - (e + t) * μ ^ 2) /
        ((t + μ) ^ 2 * (2 * t - μ) ^ 3)) μ := by
  unfold piM
  convert ((((hasDerivAt_const μ t).mul
    ((hasDerivAt_const μ t).sub (hasDerivAt_id μ))).mul
    (((hasDerivAt_const μ e).add (hasDerivAt_id μ)).pow 2)).div
    (((hasDerivAt_const μ t).add (hasDerivAt_id μ)).mul
      (((hasDerivAt_const μ (2 * t)).sub (hasDerivAt_id μ)).pow 2))
    (mul_ne_zero hadd (pow_ne_zero 2 hsub))) using 1 <;>
    first
    | rfl
    | ((try dsimp) <;> (try field_simp [hadd, hsub]) <;> ring)

theorem solution (t e μ : ℝ) (ht : 0 < t) (he0 : 0 ≤ e) (he : e < 2 * t)
    (hμ0 : 0 ≤ μ) (hμt : μ ≤ t) :
    HasDerivAt (fun x => piM t x e)
      (2 * t * (e + μ) * (e + t) / ((t + μ) ^ 2 * (2 * t - μ) ^ 3) *
        (r1 t e - μ) * (r2 t e + μ)) μ := by
  have hadd : t + μ ≠ 0 := by linarith
  have hsub : 2 * t - μ ≠ 0 := by linarith
  have het : e + t ≠ 0 := by linarith
  have hsq : 0 ≤ 3 * (4 * t ^ 2 - e ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * t - e)
      (by linarith : 0 ≤ 2 * t + e)]
  have hroot : (e + t) * (r1 t e - μ) * (r2 t e + μ) =
      t ^ 2 * (2 * t - e) + t * (e - 2 * t) * μ - (e + t) * μ ^ 2 := by
    unfold r1 r2
    set s := Real.sqrt (3 * (4 * t ^ 2 - e ^ 2))
    have hs : s ^ 2 = 3 * (4 * t ^ 2 - e ^ 2) := Real.sq_sqrt hsq
    field_simp [het]
    ring_nf
    rw [hs]
    ring
  convert profit_deriv t e μ hadd hsub using 1
  calc
    2 * t * (e + μ) * (e + t) / ((t + μ) ^ 2 * (2 * t - μ) ^ 3) *
        (r1 t e - μ) * (r2 t e + μ) =
      2 * t * (e + μ) * ((e + t) * (r1 t e - μ) * (r2 t e + μ)) /
        ((t + μ) ^ 2 * (2 * t - μ) ^ 3) := by ring
    _ = _ := by rw [hroot]
