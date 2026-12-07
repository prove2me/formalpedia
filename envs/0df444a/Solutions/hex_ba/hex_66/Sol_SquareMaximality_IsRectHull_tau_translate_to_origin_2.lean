-- Prove2me | solution 2 for SquareMaximality.IsRectHull.tau_translate_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:49:09.128438+00:00
-- url     : https://prove2.me/submissions/ada92e4f-0c3d-4f2c-9bcc-64d94aa27ff6

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (_hHull : IsRectHull S a b r s) :
    tau (translateFinset (-a) (-b) S) = tau S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
