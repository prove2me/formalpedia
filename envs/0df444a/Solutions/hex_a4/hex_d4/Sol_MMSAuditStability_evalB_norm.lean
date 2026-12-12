-- Prove2me | solution 1 for MMSAuditStability.evalB_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:31:53.038843+00:00
-- url     : https://prove2.me/submissions/f6494e31-ee73-44b5-8e07-460f90cf7f37

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_32.hex_b5.Thm_MMSAuditStability_evalP_norm

open MMSAuditStability

theorem solution (u w : Int) (P : BPoly) :
    evalB u w (bNorm P) = evalB u w P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    unfold bNorm
    cases hrs : bNorm rs with
    | nil =>
      rw [hrs] at ih
      have h0 : evalB u w rs = 0 := ih.symm
      cases hr : polyNorm r with
      | nil =>
        have hev : evalP u r = 0 := by rw [← evalP_norm u r, hr]; rfl
        change 0 = evalP u r + w * evalB u w rs
        rw [hev, h0, Int.mul_zero]; rfl
      | cons c cs =>
        change evalP u (c :: cs) + w * 0 = evalP u r + w * evalB u w rs
        rw [← hr, evalP_norm, h0]
    | cons n ns =>
      rw [hrs] at ih
      change evalP u (polyNorm r) + w * evalB u w (n :: ns) = evalP u r + w * evalB u w rs
      rw [evalP_norm, ih]
