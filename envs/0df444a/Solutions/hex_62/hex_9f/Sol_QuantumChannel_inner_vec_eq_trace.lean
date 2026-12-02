-- Prove2me | solution 1 for QuantumChannel.inner_vec_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:28.009848+00:00
-- url     : https://prove2.me/submissions/009d0e9c-09be-4835-8e38-b9a845d87dac

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_6c.hex_c9.Thm_QuantumChannel_vec_apply

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
  (b : OrthonormalBasis ι ℂ ℋ₂)
  (A B : ℋ₂ →ₗ[ℂ] ℋ₁) :
  inner ℂ (vec b.toBasis A) (vec b.toBasis B) = Tr (A† ∘ₗ B) := by
  calc
    inner ℂ (vec b.toBasis A) (vec b.toBasis B)
        = ∑ i : ι, inner ℂ (A (b i)) (B (b i)) := by
      simp [vec_apply, inner_sum, sum_inner, b.inner_eq_ite]
    _ = ∑ i : ι, inner ℂ (b i) ((A† ∘ₗ B) (b i)) := by
      simp [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    _ = ∑ i : ι, b.toBasis.coord i ((A† ∘ₗ B) (b i)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hcoord : b.toBasis.coord i = (innerSL ℂ (b i)).toLinearMap := by
        ext j
        simp [b.repr_apply_apply]
      simp [hcoord]
    _ = Tr (A† ∘ₗ B) := by
      simp [Tr, LinearMap.trace_eq_matrix_trace (b := b.toBasis) (f := A† ∘ₗ B),
        Matrix.trace, LinearMap.toMatrix_apply]
end QuantumChannel
