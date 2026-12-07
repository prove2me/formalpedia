-- Prove2me | solution 2 for ErdosGirth.indep_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:18.544486+00:00
-- url     : https://prove2.me/submissions/17b585b1-39ea-489d-a193-f3644693d77e

module
public import Mathlib
public import Definitions.hex_38.hex_53.Def_GirthLib_ErdosGirthAux
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosGirth
theorem solution {m t : ℕ} (S : Finset (Sym2 (Fin m))) : 0 ≤ indep m t S := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
