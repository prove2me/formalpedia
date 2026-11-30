-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.det_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:55.920876+00:00
-- url     : https://prove2.me/submissions/fb9e9087-528b-4d1f-8235-860de6463a23

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_e3.hex_db.Thm_GlobalTheory_TraceCasimir_det_mul_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)
namespace GlobalTheory.TraceCasimir
theorem _root_.solution (u : A) : (gram b).det • u = ∑ l, trL (u * dualD b l) • b l := by
  conv_lhs => rw [← b.sum_repr u]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, det_mul_repr]
end GlobalTheory.TraceCasimir
