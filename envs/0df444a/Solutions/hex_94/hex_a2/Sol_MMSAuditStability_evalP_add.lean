-- Prove2me | solution 1 for MMSAuditStability.evalP_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:24:11.847106+00:00
-- url     : https://prove2.me/submissions/c96aab4e-ee0d-4ee2-b884-456405abdf1d

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x : Int) (p q : List Int) :
    evalP x (polyAdd p q) = evalP x p + evalP x q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y ys => change y + x * evalP x ys = 0 + (y + x * evalP x ys); omega
  | cons a as ih =>
    cases q with
    | nil => change a + x * evalP x as = (a + x * evalP x as) + 0; omega
    | cons b bs =>
      change (a + b) + x * evalP x (polyAdd as bs)
             = (a + x * evalP x as) + (b + x * evalP x bs)
      rw [ih bs, Int.mul_add]; omega
