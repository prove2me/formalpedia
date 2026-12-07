-- Prove2me | solution 2 for GlobalTheory.FibLine.hPoly_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:25:48.041726+00:00
-- url     : https://prove2.me/submissions/e3ed5467-3a9c-421b-8512-d0b6bbfd4d9f

import Mathlib
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HPolyAddTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open GlobalTheory GlobalTheory.FibLine
theorem solution (k : ℕ) : hPoly (k + 2) = X 0 * hPoly (k + 1) - X 1 * hPoly k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
