-- Prove2me | solution 1 for GlobalTheory.BrNormCompare.factor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:50.015037+00:00
-- url     : https://prove2.me/submissions/a7fad307-e1e8-4772-84a5-26dbbe16fb5d

import Mathlib
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledCoisometryNorms
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.BrNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {N n : ℕ}
namespace GlobalTheory.BrNormCompare
theorem _root_.solution (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) {T : ℝ} (hT : 0 < T) :
    0 ≤ OrthogonalNormSquareSum.factor hN lam sg T :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (abs_nonneg _)) (Real.sqrt_nonneg _)
end GlobalTheory.BrNormCompare
