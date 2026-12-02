-- Prove2me | solution 1 for QuantumChannel.traceOutRight_eq_kraus_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:52.574155+00:00
-- url     : https://prove2.me/submissions/7652eb69-5fa8-4075-870c-9995607ccedf

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_7e.hex_c2.Thm_QuantumChannel_TrRight_outer_product
import Theorems.hex_b4.hex_20.Thm_QuantumChannel_tensorRightSlice_comp_outer_product
import Theorems.hex_38.hex_f0.Thm_QuantumChannel_linearMap_eq_sum_outer_product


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
    (b : OrthonormalBasis κ ℂ F) (X : L (E ⊗[ℂ] F)) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) X =
      (∑ i : κ,
        (tensorRightSlice (E := E) (F := F) b i).comp
          (X.comp (LinearMap.adjoint (tensorRightSlice (E := E) (F := F) b i))) : L E) := by
  let c : OrthonormalBasis (Fin (Module.finrank ℂ (E ⊗[ℂ] F))) ℂ (E ⊗[ℂ] F) :=
    stdOrthonormalBasis ℂ (E ⊗[ℂ] F)
  rw [linearMap_eq_sum_outer_product c X]
  rw [map_sum]
  simp_rw [TrRight_outer_product (E := E) (F := F) b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext z
  simp [LinearMap.comp_apply, ← tensorRightSlice_comp_outer_product]
end QuantumChannel
