-- Prove2me | solution 1 for QuantumChannel.choi_kraus_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:24.10968+00:00
-- url     : https://prove2.me/submissions/16bd90a0-deb1-41fc-bc4e-ef54462b4d56

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_3f.hex_14.Thm_QuantumChannel_choi_basis_expansion
import Theorems.hex_3a.hex_03.Thm_QuantumChannel_outer_product_vec_expansion
import Theorems.hex_eb.hex_c9.Thm_QuantumChannel_comp_outer_product_adjoint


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
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis ι ℂ ℋ₁) (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    choi b (∑ a : κ, krausTerm (A a)) =
      ∑ a : κ, outer_product (vec b (A a)) (vec b (A a)) := by
  classical
  rw [choi_basis_expansion]
  simp only [LinearMap.sum_apply, krausTerm]
  change
    ∑ i : ι, ∑ j : ι,
      (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)).symm
        (((∑ a : κ, (A a).comp ((outer_product (b i) (b j)).comp
          (LinearMap.adjoint (A a)))) ⊗ₜ[ℂ] outer_product (b i) (b j))) =
      ∑ a : κ, outer_product (vec b (A a)) (vec b (A a))
  simp_rw [comp_outer_product_adjoint]
  simp_rw [TensorProduct.sum_tmul]
  simp only [map_sum]
  simp_rw [outer_product_vec_expansion]
  let F : ι → ι → κ → L (ℋ₂ ⊗[ℂ] ℋ₁) :=
    fun i j a =>
      (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)).symm
        ((outer_product (A a (b i)) (A a (b j))) ⊗ₜ[ℂ] outer_product (b i) (b j))
  change ∑ i : ι, ∑ j : ι, ∑ a : κ, F i j a =
    ∑ a : κ, ∑ i : ι, ∑ j : ι, F i j a
  calc
    ∑ i : ι, ∑ j : ι, ∑ a : κ, F i j a
        = ∑ i : ι, ∑ a : κ, ∑ j : ι, F i j a := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact Finset.sum_comm
    _ = ∑ a : κ, ∑ i : ι, ∑ j : ι, F i j a := by
          exact Finset.sum_comm
end QuantumChannel
