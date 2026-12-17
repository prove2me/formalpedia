-- Prove2me | solution 1 for Sublemma.MO.mo_280908
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:14:30.541727+00:00
-- url     : https://prove2.me/submissions/10235fa5-0b82-4cb0-b54d-65438ec95898

import Mathlib
import Definitions.hex_b3.hex_96.Def_Sublemma_Rem_mo_280908

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

/-- Swapping the first two points inverts the cross-ratio: the numerator of each
factor is the denominator of the other, so the product telescopes to `1`. -/
theorem solution : ∀ a b c d : ℚ, a ≠ c → b ≠ d → a ≠ d → b ≠ c →
    cr a b c d * cr b a c d = 1 := by
  intro a b c d hac hbd had hbc
  have h1 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h2 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  simp only [cr]
  field_simp
