-- Prove2me | solution 2 for Nikodym.Scaffold.D_eq_prod_filter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:42.204916+00:00
-- url     : https://prove2.me/submissions/2069cc3b-921e-4853-b0e8-71d548160bd9

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
theorem solution (Q : Fin k → ℕ) (i : Fin k) :
    D Q i = ∏ j ∈ Finset.univ.filter (· < i), Q j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
