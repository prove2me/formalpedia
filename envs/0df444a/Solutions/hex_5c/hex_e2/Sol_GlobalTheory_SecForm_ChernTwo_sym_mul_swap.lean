-- Prove2me | solution 1 for GlobalTheory.SecForm.ChernTwo.sym_mul_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:28.466982+00:00
-- url     : https://prove2.me/submissions/e8e8fc54-6326-4888-8087-48a1637c669c

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.ChernTwo
variable {n : ℕ}
namespace GlobalTheory.SecForm.ChernTwo
theorem _root_.solution (a b c d : Fin n) : sym (a, b) * sym (c, d) = -(sym (a, d) * sym (c, b)) := by
  apply Subtype.ext
  have h (u w : Fin n ⊕ Fin n → ℂ) : ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ w =
      -(ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ u) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u w)
  have h3 : dzb b * (dz c * dzb d) = -(dzb d * (dz c * dzb b)) := by
    have e1 : dzb b * dz c = -(dz c * dzb b) := h _ _
    have e2 : dzb b * dzb d = -(dzb d * dzb b) := h _ _
    have e3 : dz c * dzb d = -(dzb d * dz c) := h _ _
    rw [← mul_assoc, e1, neg_mul, mul_assoc, e2, mul_neg, ← mul_assoc, e3, neg_mul, neg_neg, mul_assoc]
  change dz a * dzb b * (dz c * dzb d) = -(dz a * dzb d * (dz c * dzb b))
  rw [mul_assoc, h3, mul_neg, mul_assoc]
end GlobalTheory.SecForm.ChernTwo
