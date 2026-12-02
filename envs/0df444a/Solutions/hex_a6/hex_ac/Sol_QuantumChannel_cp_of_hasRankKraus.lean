-- Prove2me | solution 1 for QuantumChannel.cp_of_hasRankKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:50:56.900155+00:00
-- url     : https://prove2.me/submissions/5bff4d18-e15a-4622-b1be-3141fae54266

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_0d.hex_d3.Thm_QuantumChannel_cp_of_hasKraus
import Theorems.hex_00.hex_1b.Thm_QuantumChannel_hasKraus_of_hasRankKraus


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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    HasRankKraus b Φ → IsCompletelyPositive Φ := by
  intro hΦ
  exact cp_of_hasKraus Φ (hasKraus_of_hasRankKraus b Φ hΦ)
end QuantumChannel
