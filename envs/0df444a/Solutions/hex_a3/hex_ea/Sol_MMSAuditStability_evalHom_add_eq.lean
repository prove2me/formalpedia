-- Prove2me | solution 1 for MMSAuditStability.evalHom_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:26:53.017212+00:00
-- url     : https://prove2.me/submissions/646b6500-e757-411a-a65f-285a20aaa31b

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_29.hex_ac.Thm_MMSAuditStability_length_polyAdd_eq

open MMSAuditStability

theorem solution (x y : Int) (p q : List Int) (h : p.length = q.length) :
    evalHom x y (polyAdd p q) = evalHom x y p + evalHom x y q := by
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases q with
    | nil => cases h
    | cons b bs =>
      have hlen : as.length = bs.length := Nat.succ.inj h
      change (a + b) * (y ^ (polyAdd as bs).length) + x * evalHom x y (polyAdd as bs)
             = (a * (y ^ as.length) + x * evalHom x y as) + (b * (y ^ bs.length) + x * evalHom x y bs)
      rw [length_polyAdd_eq as bs hlen, hlen, ih bs hlen, Int.add_mul, Int.mul_add]
      omega
