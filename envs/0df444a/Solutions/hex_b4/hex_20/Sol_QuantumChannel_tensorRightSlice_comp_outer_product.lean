-- Prove2me | solution 1 for QuantumChannel.tensorRightSlice_comp_outer_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:39.766935+00:00
-- url     : https://prove2.me/submissions/dbee931e-11d4-4527-8a31-c4f0dde01944

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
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
    {κ : Type*} [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (i : κ) (u v : E ⊗[ℂ] F) :
    (tensorRightSlice (E := E) (F := F) b i).comp
        ((outer_product u v).comp
          (LinearMap.adjoint (tensorRightSlice (E := E) (F := F) b i))) =
      outer_product
        (tensorRightSlice (E := E) (F := F) b i u)
        (tensorRightSlice (E := E) (F := F) b i v) := by
  exact @comp_outer_product_adjoint (E ⊗[ℂ] F) inferInstance E inferInstance
    (tensorRightSlice (E := E) (F := F) b i) u v
end QuantumChannel
