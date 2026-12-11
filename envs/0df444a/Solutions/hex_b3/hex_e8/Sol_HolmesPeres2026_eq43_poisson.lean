-- Prove2me | solution 1 for HolmesPeres2026.eq43_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:07:16.276537+00:00
-- url     : https://prove2.me/submissions/bea48521-e9e9-4d08-ab38-4c644da61f51

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

theorem solution (μ : ℝ) (j : ℕ) (s : ℝ) :
    s * deriv (fun s => poissonP (s * μ) j) s =
      (j : ℝ) * poissonP (s * μ) j - ((j : ℝ) + 1) * poissonP (s * μ) (j + 1) := by
  have hd : HasDerivAt (fun s : ℝ => poissonP (s * μ) j)
      ((Real.exp (-(s * μ)) * (-μ) * (s * μ) ^ j +
        Real.exp (-(s * μ)) * ((j : ℝ) * (s * μ) ^ (j - 1) * μ)) / (j.factorial : ℝ)) s := by
    unfold poissonP
    have h1 : HasDerivAt (fun s : ℝ => s * μ) μ s := by
      simpa using (hasDerivAt_id s).mul_const μ
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s * μ))) (Real.exp (-(s * μ)) * (-μ)) s :=
      (h1.neg).exp
    have h3 : HasDerivAt (fun s : ℝ => (s * μ) ^ j) ((j : ℝ) * (s * μ) ^ (j - 1) * μ) s :=
      h1.pow j
    exact (h2.mul h3).div_const _
  rw [hd.deriv]
  unfold poissonP
  rw [Nat.factorial_succ]
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hpow : s * ((j : ℝ) * (s * μ) ^ (j - 1) * μ) = (j : ℝ) * (s * μ) ^ j := by
    cases j with
    | zero => simp
    | succ i =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  push_cast
  field_simp
  linear_combination hpow
