-- Prove2me | solution 1 for QuantumChannel.isPositiveMap_of_hasRankKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:57.098539+00:00
-- url     : https://prove2.me/submissions/e8a11acb-0b6e-407c-ab9e-edf5103dff5a

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Theorems.hex_00.hex_1b.Thm_QuantumChannel_hasKraus_of_hasRankKraus
import Theorems.hex_c4.hex_53.Thm_QuantumChannel_isPositiveMap_of_hasKraus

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
    HasRankKraus b Φ → IsPositiveMap Φ :=
  isPositiveMap_of_hasKraus Φ ∘
    hasKraus_of_hasRankKraus b Φ
end QuantumChannel
