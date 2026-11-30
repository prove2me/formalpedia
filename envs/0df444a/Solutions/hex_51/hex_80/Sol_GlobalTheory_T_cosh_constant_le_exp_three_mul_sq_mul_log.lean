-- Prove2me | solution 1 for GlobalTheory.T.cosh_constant_le_exp_three_mul_sq_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:36.675028+00:00
-- url     : https://prove2.me/submissions/d37b6b6c-fac9-4da9-89b0-c8b0e96206ca

import Mathlib
import Definitions.hex_b7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshConstNumericalBound
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_2d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshConstNumericalBoundStatement
import Theorems.hex_36.hex_2d.Thm_GlobalTheory_CartanInt_cosh_const_numerical_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ), (18 / 5 * max 1 (3 / 2 * ((p + q : ℕ) : ℝ) ^ 2) / ((p + q : ℕ) : ℝ)) ^ ((p + q) ^ 2) * (9 / 2) ^ (p ^ 2 + q ^ 2) / Real.pi ^ (p * q) * (2 ^ (2 * (p + q) * min p q) * (2 * Real.pi / (2 / ((((p + q : ℕ) : ℝ) + 1) / 2)) ^ 2) ^ (p * q)) ≤ Real.exp (3 * ((p + q : ℕ) : ℝ) ^ 2 * Real.log (((p + q : ℕ) : ℝ) + 2)) := by
  first | exact @GlobalTheory.CartanInt.cosh_const_numerical_bound | exact GlobalTheory.CartanInt.cosh_const_numerical_bound | (intros; apply GlobalTheory.CartanInt.cosh_const_numerical_bound <;> assumption)
end _root_.GlobalTheory.T
