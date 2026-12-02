-- Prove2me | solution 1 for QuantumChannel.TrRight_outer_product_tmul_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:35.129157+00:00
-- url     : https://prove2.me/submissions/9379e59a-02e9-4c49-9cf5-a19d88e31d28

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_ef.hex_26.Thm_QuantumChannel_trace_outer_product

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
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (i j : κ) (x y : E) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F)
      (outer_product (x ⊗ₜ[ℂ] b i) (y ⊗ₜ[ℂ] b j)) =
        if i = j then outer_product x y else 0 := by
  dsimp [traceOutRight]
  have hconj :
      conjugateEnd (TensorProduct.comm ℂ E F)
        (outer_product (x ⊗ₜ[ℂ] b i) (y ⊗ₜ[ℂ] b j)) =
        outer_product (b i ⊗ₜ[ℂ] x) (b j ⊗ₜ[ℂ] y) := by
    apply LinearMap.ext
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp [conjugateEnd, outer_product]
    · intro a c
      simp [conjugateEnd, outer_product_eq_rankOne, TensorProduct.inner_tmul, mul_comm]
    · intro z w hz hw
      simp [hz, hw]
  rw [hconj]
  rw [← endomorphismTensorEquiv_symm_outer_product (E := F) (F := E) (b i) (b j) x y]
  rw [traceOutLeft_tmul]
  rw [trace_outer_product]
  by_cases hij : i = j
  · subst j
    simp
  · simp [b.inner_eq_ite, hij]
end QuantumChannel
