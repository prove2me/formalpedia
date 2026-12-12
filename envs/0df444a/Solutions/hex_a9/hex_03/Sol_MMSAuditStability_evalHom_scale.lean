-- Prove2me | solution 1 for MMSAuditStability.evalHom_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:27:09.738529+00:00
-- url     : https://prove2.me/submissions/e109abd3-a548-4fd3-bdd9-bb556898672e

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_27.hex_c2.Thm_MMSAuditStability_length_polyScale

open MMSAuditStability

theorem solution (x y c : Int) (p : List Int) :
    evalHom x y (polyScale c p) = c * evalHom x y p := by
  induction p with
  | nil => change 0 = c * 0; exact (Int.mul_zero c).symm
  | cons a as ih =>
    change (c * a) * (y ^ (polyScale c as).length) + x * evalHom x y (polyScale c as)
           = c * (a * (y ^ as.length) + x * evalHom x y as)
    rw [length_polyScale, ih, Int.mul_add, Int.mul_assoc, Int.mul_left_comm x c (evalHom x y as)]
