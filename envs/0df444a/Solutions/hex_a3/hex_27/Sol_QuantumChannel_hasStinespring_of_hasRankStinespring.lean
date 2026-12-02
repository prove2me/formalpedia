-- Prove2me | solution 1 for QuantumChannel.hasStinespring_of_hasRankStinespring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:42:41.162766+00:00
-- url     : https://prove2.me/submissions/2565285e-0d38-4137-a171-187b775e9a1f

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence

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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankStinespring b Φ → HasStinespring Φ := by
  rintro ⟨ℋ₃, inst, _, hstinespring⟩
  exact ⟨ℋ₃, inst, hstinespring⟩
end QuantumChannel
