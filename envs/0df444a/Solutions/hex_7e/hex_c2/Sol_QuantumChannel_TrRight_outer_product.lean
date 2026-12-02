-- Prove2me | solution 1 for QuantumChannel.TrRight_outer_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:13.848598+00:00
-- url     : https://prove2.me/submissions/c457c921-2c5f-406d-9eca-4aa5afd9f414

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_e2.hex_b5.Thm_QuantumChannel_tensorRightSlice_expand
import Theorems.hex_8d.hex_f2.Thm_QuantumChannel_TrRight_outer_product_tmul_basis
import Theorems.hex_cd.hex_3d.Thm_QuantumChannel_outer_product_sum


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
    (b : OrthonormalBasis κ ℂ F) (u v : E ⊗[ℂ] F) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) (outer_product u v) =
      ∑ i : κ,
        outer_product
          (tensorRightSlice (E := E) (F := F) b i u)
          (tensorRightSlice (E := E) (F := F) b i v) := by
  classical
  conv_lhs =>
    rw [tensorRightSlice_expand (E := E) (F := F) b u,
      tensorRightSlice_expand (E := E) (F := F) b v]
    rw [outer_product_sum]
  simp only [map_sum]
  simp_rw [TrRight_outer_product_tmul_basis]
  simp
end QuantumChannel
