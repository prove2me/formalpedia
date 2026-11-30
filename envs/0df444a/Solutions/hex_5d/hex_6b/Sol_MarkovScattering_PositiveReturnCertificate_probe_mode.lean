-- Prove2me | solution 1 for MarkovScattering.PositiveReturnCertificate.probe_mode
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:02:35.713178+00:00
-- url     : https://prove2.me/submissions/067db301-fb98-416a-870f-2cdd328e4ba5

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four positive settings certify a single visible pole of a finite positive
return spectrum. The spectral representation of reversible returns is the input
to this algebraic theorem. -/

namespace MarkovScattering.PositiveReturnCertificate

open scoped BigOperators

end MarkovScattering.PositiveReturnCertificate

open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators
theorem solution (r c : ℝ) (hc : c < 1) :
    probe r (mode c) =
      (c-r)^2 / ((1-(1/4)*c) * (1-(1/2)*c) * (1-(3/4)*c) * (1-c)) := by
  have h1 : 1 - (1/4 : ℝ)*c ≠ 0 := by linarith
  have h2 : 1 - (1/2 : ℝ)*c ≠ 0 := by linarith
  have h3 : 1 - (3/4 : ℝ)*c ≠ 0 := by linarith
  have h4 : 1 - c ≠ 0 := by linarith
  unfold probe mode
  simp only [one_mul]
  generalize hq1 : (1 - (1/4 : ℝ)*c) = q1 at *
  generalize hq2 : (1 - (1/2 : ℝ)*c) = q2 at *
  generalize hq3 : (1 - (3/4 : ℝ)*c) = q3 at *
  generalize hq4 : (1 - c) = q4 at *
  field_simp [h1, h2, h3, h4]
  subst q1
  subst q2
  subst q3
  subst q4
  ring
