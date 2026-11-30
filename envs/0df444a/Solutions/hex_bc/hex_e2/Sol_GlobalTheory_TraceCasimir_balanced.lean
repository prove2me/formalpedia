-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.balanced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:37:50.630984+00:00
-- url     : https://prove2.me/submissions/750db95b-62cb-4123-b665-bcf233b9ecc6

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_65.hex_e2.Thm_GlobalTheory_TraceCasimir_trL_comm
import Theorems.hex_aa.hex_94.Thm_GlobalTheory_TraceCasimir_det_smul_eq
import Theorems.hex_c1.hex_6c.Thm_P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88
import Theorems.hex_af.hex_30.Thm_GlobalTheory_TraceCasimir_det_ne_zero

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
theorem _root_.solution (c : A) :
    ∑ k, (c * b k) ⊗ₜ[ℤ] dualD b k = ∑ k, b k ⊗ₜ[ℤ] (dualD b k * c) := by
  haveI : Module.Free ℤ (A ⊗[ℤ] A) := Module.Free.of_basis (b.tensorProduct b)
  apply smul_right_injective (A ⊗[ℤ] A) (det_ne_zero b hnd)
  dsimp only
  simp only [Finset.smul_sum]
  have hL : ∀ k, (gram b).det • ((c * b k) ⊗ₜ[ℤ] dualD b k) =
      ∑ l, trL (c * b k * dualD b l) • (b l ⊗ₜ[ℤ] dualD b k) := by
    intro k
    rw [TensorProduct.smul_tmul', det_smul_eq, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul']
  have hR : ∀ k, (gram b).det • (b k ⊗ₜ[ℤ] (dualD b k * c)) =
      ∑ l, trL (b l * (dualD b k * c)) • (b k ⊗ₜ[ℤ] dualD b l) := by
    intro k
    rw [← TensorProduct.tmul_smul, det_smul_eq' b hnd, TensorProduct.tmul_sum]
    simp only [TensorProduct.tmul_smul]
  simp only [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [mul_assoc, trL_comm, mul_assoc]
end GlobalTheory.TraceCasimir
