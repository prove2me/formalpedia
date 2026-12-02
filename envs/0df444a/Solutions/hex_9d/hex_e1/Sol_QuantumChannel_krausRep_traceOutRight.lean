-- Prove2me | solution 1 for QuantumChannel.krausRep_traceOutRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:58.745037+00:00
-- url     : https://prove2.me/submissions/07ab7d4a-005c-4004-8af8-059fa35ba9d6

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_51.hex_45.Thm_QuantumChannel_traceOutRight_eq_kraus_sum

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
    (b : OrthonormalBasis κ ℂ F) :
    KrausRep (ℋ₁ := E ⊗[ℂ] F) (ℋ₂ := E)
      (traceOutRight (ℋ₂ := E) (ℋ₃ := F)) κ := by
  refine ⟨fun i => tensorRightSlice (E := E) (F := F) b i, ?_⟩
  intro X
  exact traceOutRight_eq_kraus_sum b X
end QuantumChannel
