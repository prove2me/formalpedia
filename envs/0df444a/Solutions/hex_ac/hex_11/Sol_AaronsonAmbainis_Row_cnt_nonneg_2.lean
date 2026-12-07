-- Prove2me | solution 2 for AaronsonAmbainis.Row.cnt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:03.311426+00:00
-- url     : https://prove2.me/submissions/c2654dfd-7cbd-4603-807a-d5abb8b31d01

import Definitions.hex_26.hex_ce.Def_AaronsonAmbainis_Row_Extension
import Definitions.hex_2f.hex_4e.Def_AaronsonAmbainis_Row_Degree
import Definitions.hex_26.hex_82.Def_AaronsonAmbainis_Row_Gadget
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset Polynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β]
omit [Fintype ι]
theorem solution (S : β → Finset ι) (i : ι) (w : Cube β) : 0 ≤ cnt S i w := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
