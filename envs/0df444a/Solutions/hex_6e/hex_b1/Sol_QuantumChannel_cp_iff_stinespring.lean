-- Prove2me | solution 1 for QuantumChannel.cp_iff_stinespring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:50.293053+00:00
-- url     : https://prove2.me/submissions/2bced540-a027-4189-8585-891b3440f713

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_c6.hex_ec.Thm_QuantumChannel_amplificationPositive_of_cp
import Theorems.hex_db.hex_2a.Thm_QuantumChannel_hasStinespring_of_amplificationPositive
import Theorems.hex_cf.hex_d1.Thm_QuantumChannel_cp_of_hasStinespring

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
    IsCompletelyPositive Φ ↔ HasStinespring Φ := by
  exact ⟨hasStinespring_of_amplificationPositive Φ ∘ amplificationPositive_of_cp Φ,
    cp_of_hasStinespring Φ⟩
end QuantumChannel
