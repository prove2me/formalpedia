-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:17.399184+00:00
-- url     : https://prove2.me/submissions/20a52154-a436-4f4e-956f-39e40156225f

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_52.hex_82.Thm_GlobalTheory_TraceCasimir_eq_zero_of_trL_mul_basis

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
theorem _root_.solution : (gram b).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  apply hv0
  have hx : ∑ k, v k • b k = 0 := by
    apply eq_zero_of_trL_mul_basis b hnd
    intro l
    have := congrFun hv l
    simp only [Matrix.vecMul, dotProduct, gram, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, smul_eq_mul]
    exact this
  funext k
  exact Fintype.linearIndependent_iff.mp b.linearIndependent v hx k
end GlobalTheory.TraceCasimir
