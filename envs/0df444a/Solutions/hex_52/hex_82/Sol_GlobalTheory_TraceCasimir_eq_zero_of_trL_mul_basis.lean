-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.eq_zero_of_trL_mul_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:55.412881+00:00
-- url     : https://prove2.me/submissions/fcbc8e5f-3a50-4a09-87fb-629e13444714

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_e1.hex_10.Thm_GlobalTheory_TraceCasimir_trL_apply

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
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd
namespace GlobalTheory.TraceCasimir
theorem _root_.solution (v : A) (hv : ∀ k, trL (v * b k) = 0) : v = 0 := by
  apply hnd v
  intro y
  rw [← trL_apply]
  conv_lhs => rw [← b.sum_repr y]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, hv, smul_zero,
    Finset.sum_const_zero]
end GlobalTheory.TraceCasimir
