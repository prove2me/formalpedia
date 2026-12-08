-- Prove2me | solution 3 for Sendov.continuous_prod_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:52:35.013274+00:00
-- url     : https://prove2.me/submissions/5b6f5b59-dc01-48d7-a029-79c7dc759009

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_f4.hex_47.Def_Sendov_Reduction_Setup
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
set_option autoImplicit false
open Sendov
open Polynomial MeasureTheory
theorem solution (a : ℝ) (q : Multiset ℂ) :
    Continuous fun t : ℝ =>
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prod; first | fun_prop | continuity | measurability | simp_all | aesop)
