-- Prove2me | solution 1 for QuantumChannel.dualTensorHom_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:23.112459+00:00
-- url     : https://prove2.me/submissions/2dc192e8-a3d4-497a-ad7c-c15977ac1aee

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic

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
    {R : Type*} [CommSemiring R]
    {M M' N N' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
    [Module R M] [Module R M'] [Module R N] [Module R N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : (Module.Dual R M) ⊗[R] N) :
    (dualTensorHom R M' N') (TensorProduct.map f.dualMap g x)
      = g ∘ₗ (dualTensorHom R M N x) ∘ₗ f := by
  refine TensorProduct.induction_on x ?h0 ?htmul ?hadd
  · simp
  · intro φ n
    -- Both sides are linear maps, so use ext to compare them pointwise.
    ext m'
    -- Simplify `map_tmul`, `dualTensorHom_apply`, and `dualMap_apply` with simp.
    simp [dualTensorHom_apply]
  · intro x y hx hy
    simp only [map_add, hx, hy]
    ext _
    simp
end QuantumChannel
