-- Prove2me | solution 1 for ChoresWMMS.correction_quotient_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:24:47.617308+00:00
-- url     : https://prove2.me/submissions/6cb793fc-3a24-486a-8632-d99f60faa815

import Mathlib

theorem solution (Q : ℝ → ℝ) (J s : ℝ) (hs : s ≠ 0) (hQ : HasDerivAt Q (J / s) s) :
    HasDerivAt (fun x => Q x / x) ((J - Q s) / s ^ 2) s := by
  have h : HasDerivAt (fun x => Q x / x) ((J / s * 1 * s - Q s * 1) / s ^ 2) s :=
    hQ.div (hasDerivAt_id' s) hs |>.congr_deriv (by ring)
  refine h.congr_deriv ?_
  field_simp
