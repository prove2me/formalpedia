-- Prove2me | solution 1 for DualChowExtensions.evalP_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:12:29.683196+00:00
-- url     : https://prove2.me/submissions/06d5e0b1-bc55-431f-9805-47def89585bf

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (x : Int) (p q : List Int) :
    evalP x (polyAdd p q) = evalP x p + evalP x q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y ys =>
      change y + x * evalP x ys = 0 + (y + x * evalP x ys)
      omega
  | cons a as ih =>
    cases q with
    | nil =>
      change a + x * evalP x as = (a + x * evalP x as) + 0
      omega
    | cons b bs =>
      change (a + b) + x * evalP x (polyAdd as bs)
             = (a + x * evalP x as) + (b + x * evalP x bs)
      rw [ih bs, Int.mul_add]
      omega
