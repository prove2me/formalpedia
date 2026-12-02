-- Prove2me | solution 1 for QuantumChannel.choi_iff_rank_kraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:54.020924+00:00
-- url     : https://prove2.me/submissions/1e27a5f0-d4c1-43a2-8801-b2919e03eb00

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
import Theorems.hex_52.hex_55.Thm_QuantumChannel_choiPositive_of_hasRankKraus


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
    ChoiPositive b Φ ↔ HasRankKraus b Φ := by
  exact ⟨hasRankKraus_of_choiPositive b Φ, choiPositive_of_hasRankKraus b Φ⟩
end QuantumChannel
