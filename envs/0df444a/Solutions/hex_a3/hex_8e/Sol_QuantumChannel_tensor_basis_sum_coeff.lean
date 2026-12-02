-- Prove2me | solution 1 for QuantumChannel.tensor_basis_sum_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:09.880654+00:00
-- url     : https://prove2.me/submissions/9025593d-a874-41d0-8735-7738934a44e9

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_1c.hex_04.Thm_QuantumChannel_basis_outer_coeff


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
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι ℂ E) (p q : ι) (S : ι → ι → L F) :
    (TensorProduct.rid ℂ (L F) : (L F ⊗[ℂ] ℂ) →ₗ[ℂ] L F)
      ((TensorProduct.map LinearMap.id
        { toFun := fun X : L E =>
            b.coord q (X ((InnerProductSpace.toDual ℂ E).symm ((b.coord p).toContinuousLinearMap)))
          map_add' := by intro X Y; simp
          map_smul' := by intro c X; simp })
        (∑ i : ι, ∑ j : ι, S i j ⊗ₜ[ℂ] outer_product (b i) (b j))) =
      S p q := by
  classical
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · have hcoeff :
          (b.repr ((outer_product (b p) (b q))
            ((InnerProductSpace.toDual ℂ E).symm
              (LinearMap.toContinuousLinearMap (b.coord p))))) q = 1 := by
          simpa using (basis_outer_coeff b p q p q)
      simp [Module.Basis.coord_apply, hcoeff]
    · intro j _ hjq
      have hcoeff :
          (b.repr ((outer_product (b p) (b j))
            ((InnerProductSpace.toDual ℂ E).symm
              (LinearMap.toContinuousLinearMap (b.coord p))))) q = 0 := by
          simpa [hjq] using (basis_outer_coeff b p q p j)
      simp [Module.Basis.coord_apply, hcoeff]
    · intro hq
      simp at hq
  · intro i _ hip
    apply Finset.sum_eq_zero
    intro j _
    have hcoeff :
        (b.repr ((outer_product (b i) (b j))
          ((InnerProductSpace.toDual ℂ E).symm
            (LinearMap.toContinuousLinearMap (b.coord p))))) q = 0 := by
        simpa [hip] using (basis_outer_coeff b p q i j)
    simp [Module.Basis.coord_apply, hcoeff]
  · intro hp
    simp at hp
end QuantumChannel
