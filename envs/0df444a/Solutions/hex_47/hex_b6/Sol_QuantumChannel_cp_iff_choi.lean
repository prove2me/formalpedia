-- Prove2me | solution 1 for QuantumChannel.cp_iff_choi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:34.586192+00:00
-- url     : https://prove2.me/submissions/fd5bb03b-0a33-488e-ac36-d01b0c189870

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_ca.hex_ad.Thm_QuantumChannel_choiPositive_of_cp
import Theorems.hex_f1.hex_b9.Thm_QuantumChannel_cp_of_choiPositive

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
    (b : Module.Basis κ ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ ChoiPositive b Φ := by
  exact ⟨choiPositive_of_cp b Φ, cp_of_choiPositive b Φ⟩
end QuantumChannel
