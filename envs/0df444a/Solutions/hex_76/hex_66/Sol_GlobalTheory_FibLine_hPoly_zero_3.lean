-- Prove2me | solution 3 for GlobalTheory.FibLine.hPoly_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:17.119194+00:00
-- url     : https://prove2.me/submissions/64f4ab8b-f927-4f8a-b737-d4a2454e8d91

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
theorem solution : hPoly 0 = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
