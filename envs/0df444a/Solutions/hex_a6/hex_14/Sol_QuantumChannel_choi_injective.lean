-- Prove2me | solution 1 for QuantumChannel.choi_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:25.530073+00:00
-- url     : https://prove2.me/submissions/8e11dacb-4a3c-4e76-8563-9cb354d1ecf5

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_5d.hex_02.Thm_QuantumChannel_choi_basis_apply_eq_of_choi_eq
import Theorems.hex_15.hex_a4.Thm_QuantumChannel_linearMap_eq_sum_basis_outer_product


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
    (b : Module.Basis ι ℂ ℋ₁) :
    Function.Injective (choi b : T ℋ₁ ℋ₂ → L (ℋ₂ ⊗[ℂ] ℋ₁)) := by
  intro Φ Ψ h
  apply LinearMap.ext
  intro X
  conv_lhs => rw [linearMap_eq_sum_basis_outer_product b X]
  conv_rhs => rw [linearMap_eq_sum_basis_outer_product b X]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [choi_basis_apply_eq_of_choi_eq b h i j]
end QuantumChannel
