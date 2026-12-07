-- Prove2me | solution 2 for Sendov.sum_map_one_sub_re
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:41.731843+00:00
-- url     : https://prove2.me/submissions/04512013-8e59-4da5-88c0-2ff3f3058eab

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_35.hex_86.Def_Sendov_Boundary
set_option autoImplicit false
open Sendov
open Polynomial
theorem solution (s : Multiset ℂ) :
    (s.map (fun v => 1 - v.re)).sum = (s.card : ℝ) - (s.map (fun v => v.re)).sum := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
