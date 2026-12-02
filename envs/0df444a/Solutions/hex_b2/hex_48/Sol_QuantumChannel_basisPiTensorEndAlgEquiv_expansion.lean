-- Prove2me | solution 1 for QuantumChannel.basisPiTensorEndAlgEquiv_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:55.315711+00:00
-- url     : https://prove2.me/submissions/523382ff-f2e8-4012-8903-d977c993985a

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Theorems.hex_ef.hex_8c.Thm_QuantumChannel_basisPiTensorEndAlgEquiv_apply_tmul_basis

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁)
    (A : L (DS n ℋ₂)) :
    basisPiTensorEndAlgEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b A =
      ∑ i : Fin n, ∑ j : Fin n,
        (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)).symm
          (((ampCStarEquiv n ℋ₂ A) i j) ⊗ₜ[ℂ] outer_product (b j) (b i)) := by
  apply TensorProduct.ext'
  intro x v
  conv_lhs => rw [← b.sum_repr v]
  rw [TensorProduct.tmul_sum, map_sum]
  simp_rw [TensorProduct.tmul_smul, map_smul,
    basisPiTensorEndAlgEquiv_apply_tmul_basis]
  rw [Finset.sum_comm]
  simp [Finset.smul_sum, endomorphismTensorEquiv_symm_tmul, outer_product, dualTensorHom_apply,
    TensorProduct.tmul_smul, OrthonormalBasis.repr_apply_apply]
end QuantumChannel
