-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleShell_add_tilt
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:11:23.168141+00:00
-- url     : https://prove2.me/submissions/baa7ab6d-f87d-4615-8a13-c07637b4eb9e

import Theorems.hex_11.hex_3b.Thm_MarkovScattering_Spacetime_cycleShell_hyperbolic
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleShell n (η + s) x = cycleBoost s (cycleShell n η x) := by
  rw [cycleShell_hyperbolic n hn, cycleShell_hyperbolic n hn]
  simp only [cycleBoost, Real.cosh_add, Real.sinh_add]
  congr 1 <;> ring
