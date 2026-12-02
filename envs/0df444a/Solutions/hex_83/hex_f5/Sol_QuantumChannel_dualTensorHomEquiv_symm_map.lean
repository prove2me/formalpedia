-- Prove2me | solution 1 for QuantumChannel.dualTensorHomEquiv_symm_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:44:57.564563+00:00
-- url     : https://prove2.me/submissions/da8a93b0-798a-4f0f-b0a8-0973ca30ddc9

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_89.hex_d3.Thm_QuantumChannel_dualTensorHom_map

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
    [Module.Free R M] [Module.Finite R M]
    [Module.Free R M'] [Module.Finite R M']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (K : M →ₗ[R] N) :
    TensorProduct.map f.dualMap g ((dualTensorHomEquiv R M N).symm K)
      = (dualTensorHomEquiv R M' N').symm (g ∘ₗ K ∘ₗ f) := by
  -- Since `dualTensorHomEquiv` is a linear equivalence, use injective to reduce to the Hom side.
  apply (dualTensorHomEquiv R M' N').injective
  -- The forward map of `dualTensorHomEquiv` is `dualTensorHom`, so the lemma above finishes the
  -- proof.
  simpa [dualTensorHomEquiv] using
    (dualTensorHom_map (R := R) (M := M) (M' := M') (N := N) (N' := N') f g
      ((dualTensorHomEquiv R M N).symm K))
end QuantumChannel
