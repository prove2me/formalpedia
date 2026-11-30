-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleDrift_eq_tanh
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:11:21.813935+00:00
-- url     : https://prove2.me/submissions/ffd9d6a4-7de2-4803-8bdd-6fed0bcc825f

import Theorems.hex_11.hex_3b.Thm_MarkovScattering_Spacetime_cycleShell_hyperbolic
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleDrift n η x = Real.tanh η := by
  have he := congrArg Prod.fst (cycleShell_hyperbolic n hn η x)
  have hp := congrArg Prod.snd (cycleShell_hyperbolic n hn η x)
  change cycleEnergy η = 2 * Real.cosh η at he
  change cycleEnergy η * cycleDrift n η x = 2 * Real.sinh η at hp
  rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff (Real.cosh_pos η).ne']
  rw [he] at hp
  linarith only [hp]
