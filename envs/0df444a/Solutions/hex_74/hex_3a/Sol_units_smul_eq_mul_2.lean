-- Prove2me | solution 2 for units_smul_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:14.903541+00:00
-- url     : https://prove2.me/submissions/d252a117-5ae6-41ec-9462-a58469461f25

import Mathlib
import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
set_option autoImplicit true
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution {F : Type*} [Field F] (a x : Fˣ) : a • x = a * x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
