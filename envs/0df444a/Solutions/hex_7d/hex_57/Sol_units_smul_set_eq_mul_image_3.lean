-- Prove2me | solution 3 for units_smul_set_eq_mul_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:18.791472+00:00
-- url     : https://prove2.me/submissions/be310777-b60e-41fc-a9d1-f769ee095129

import Mathlib
import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
set_option autoImplicit true
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution {F : Type*} [Field F] (H : Subgroup Fˣ) (a : Fˣ) :
    a • (H : Set Fˣ) = Set.image (fun x ↦ a * x) (H : Set Fˣ) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
