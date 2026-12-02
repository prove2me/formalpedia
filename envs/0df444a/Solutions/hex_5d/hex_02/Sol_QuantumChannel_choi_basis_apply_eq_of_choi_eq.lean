-- Prove2me | solution 1 for QuantumChannel.choi_basis_apply_eq_of_choi_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:46.245392+00:00
-- url     : https://prove2.me/submissions/80abf60a-a22f-47e6-91f3-453e3a2a149e

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_3f.hex_14.Thm_QuantumChannel_choi_basis_expansion
import Theorems.hex_a3.hex_8e.Thm_QuantumChannel_tensor_basis_sum_coeff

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
    (b : Module.Basis ι ℂ ℋ₁) {Φ Ψ : T ℋ₁ ℋ₂}
    (h : choi b Φ = choi b Ψ) (i j : ι) :
    Φ (outer_product (b i) (b j)) = Ψ (outer_product (b i) (b j)) := by
  have htensor :
      (∑ p : ι, ∑ q : ι,
        Φ (outer_product (b p) (b q)) ⊗ₜ[ℂ] outer_product (b p) (b q)) =
      (∑ p : ι, ∑ q : ι,
        Ψ (outer_product (b p) (b q)) ⊗ₜ[ℂ] outer_product (b p) (b q)) := by
    have h' := congrArg (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)) h
    simpa [choi_basis_expansion] using h'
  calc
    Φ (outer_product (b i) (b j)) =
        (TensorProduct.rid ℂ (L ℋ₂) : (L ℋ₂ ⊗[ℂ] ℂ) →ₗ[ℂ] L ℋ₂)
          ((TensorProduct.map LinearMap.id
            { toFun := fun X : L ℋ₁ =>
                b.coord j
                  (X ((InnerProductSpace.toDual ℂ ℋ₁).symm ((b.coord i).toContinuousLinearMap)))
              map_add' := by intro X Y; simp
              map_smul' := by intro c X; simp })
            (∑ p : ι, ∑ q : ι,
              Φ (outer_product (b p) (b q)) ⊗ₜ[ℂ] outer_product (b p) (b q))) := by
          exact (tensor_basis_sum_coeff b i j
            (fun p q => Φ (outer_product (b p) (b q)))).symm
    _ =
        (TensorProduct.rid ℂ (L ℋ₂) : (L ℋ₂ ⊗[ℂ] ℂ) →ₗ[ℂ] L ℋ₂)
          ((TensorProduct.map LinearMap.id
            { toFun := fun X : L ℋ₁ =>
                b.coord j
                  (X ((InnerProductSpace.toDual ℂ ℋ₁).symm ((b.coord i).toContinuousLinearMap)))
              map_add' := by intro X Y; simp
              map_smul' := by intro c X; simp })
            (∑ p : ι, ∑ q : ι,
              Ψ (outer_product (b p) (b q)) ⊗ₜ[ℂ] outer_product (b p) (b q))) := by
          rw [htensor]
    _ = Ψ (outer_product (b i) (b j)) := by
          exact tensor_basis_sum_coeff b i j
            (fun p q => Ψ (outer_product (b p) (b q)))
end QuantumChannel
