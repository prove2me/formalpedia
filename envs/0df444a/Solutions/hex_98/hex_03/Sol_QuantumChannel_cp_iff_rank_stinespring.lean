-- Prove2me | solution 1 for QuantumChannel.cp_iff_rank_stinespring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:55.486353+00:00
-- url     : https://prove2.me/submissions/9f4e2403-c547-49c6-bf2c-5a1293b34a10

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_f3.hex_c9.Thm_QuantumChannel_hasRankStinespring_of_cp
import Theorems.hex_51.hex_6b.Thm_QuantumChannel_cp_of_hasRankStinespring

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
    IsCompletelyPositive Φ ↔ HasRankStinespring b Φ := by
  exact ⟨hasRankStinespring_of_cp b Φ,
    cp_of_hasRankStinespring b Φ⟩
end QuantumChannel
