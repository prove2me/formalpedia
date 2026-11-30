-- Prove2me | solution 1 for N4Code.opt_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:54.81396+00:00
-- url     : https://prove2.me/submissions/7e304db6-18cb-4add-9fc6-19e938c0af01

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_68.Thm_N4Code_lambda_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} {C Ct : Code n} (hopt : ∀ D : Code n, UniversalBetter C D)
    (hEq : Equivalent C Ct) : ∀ D : Code n, UniversalBetter Ct D := by
  intro D ε hε0 hε1
  have hl : lambda C ε = lambda Ct ε := (lambda_equiv C Ct hEq ε).symm
  exact le_trans (hopt D ε hε0 hε1) (le_of_eq hl)
end N4Code
