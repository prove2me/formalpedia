-- Prove2me | solution 1 for QuantumChannel.cp_iff_kraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:40.079173+00:00
-- url     : https://prove2.me/submissions/02d595e0-ed98-4369-a4d4-0ddde54b103c

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_c6.hex_ec.Thm_QuantumChannel_amplificationPositive_of_cp
import Theorems.hex_49.hex_29.Thm_QuantumChannel_hasKraus_of_amplificationPositive
import Theorems.hex_0d.hex_d3.Thm_QuantumChannel_cp_of_hasKraus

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
    (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ HasKraus Φ := by
  exact ⟨hasKraus_of_amplificationPositive Φ ∘ amplificationPositive_of_cp Φ,
    cp_of_hasKraus Φ⟩
end QuantumChannel
