-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleDrift_add
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:12:12.062175+00:00
-- url     : https://prove2.me/submissions/279a6603-f2ad-49a1-98b2-a5e9b8cb31a5

import Theorems.hex_a3.hex_b5.Thm_MarkovScattering_Spacetime_cycleDrift_eq_tanh
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleDrift n (η + s) x =
      (cycleDrift n η x + cycleDrift n s x) /
        (1 + cycleDrift n η x * cycleDrift n s x) := by
  simp only [cycleDrift_eq_tanh n hn, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  have h0 : Real.cosh η * Real.cosh s + Real.sinh η * Real.sinh s ≠ 0 := by
    rw [← Real.cosh_add]
    exact (Real.cosh_pos _).ne'
  field_simp [(Real.cosh_pos η).ne', (Real.cosh_pos s).ne', h0]
