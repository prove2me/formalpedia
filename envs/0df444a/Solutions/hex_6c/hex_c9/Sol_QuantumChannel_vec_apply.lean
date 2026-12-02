-- Prove2me | solution 1 for QuantumChannel.vec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:19.65129+00:00
-- url     : https://prove2.me/submissions/24967ecb-94ff-4220-9d92-5d9dc6b51ebf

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
theorem _root_.solution (b : Module.Basis ι ℂ ℋ₂)
  (C : ℋ₂ →ₗ[ℂ] ℋ₁) :
  vec b C = ∑ i : ι, (C (b i)) ⊗ₜ[ℂ] (b i) := by
  have hsymm : (dualTensorHomEquiv ℂ ℋ₂ ℋ₁).symm C = ∑ i : ι, b.coord i ⊗ₜ[ℂ] C (b i) := by
    apply (dualTensorHomEquiv ℂ ℋ₂ ℋ₁).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    change C x = (dualTensorHom ℂ ℋ₂ ℋ₁ (∑ i : ι, b.coord i ⊗ₜ[ℂ] C (b i))) x
    rw [map_sum, LinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dualTensorHom_apply, map_smul, Module.Basis.coord_apply]
  rw [vec]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hsymm, map_sum,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.comm_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h : b.toDualEquiv (b i) = b.coord i := by
    simpa [Module.Basis.toDualEquiv_apply] using (Module.Basis.coe_toDual_self (b := b) i)
  rw [← h]
  exact LinearEquiv.symm_apply_apply b.toDualEquiv (b i)
end QuantumChannel
