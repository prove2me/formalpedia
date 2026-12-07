-- Prove2me | solution 2 for units_smul_set_eq_mul_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:36.960808+00:00
-- url     : https://prove2.me/submissions/f402ba39-7853-4bc8-805b-3b4b0f60bcf5

import Mathlib
import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
set_option autoImplicit true
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution {F : Type*} [Field F] (H : Subgroup Fˣ) (a : Fˣ) :
    a • (H : Set Fˣ) = Set.image (fun x ↦ a * x) (H : Set Fˣ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
