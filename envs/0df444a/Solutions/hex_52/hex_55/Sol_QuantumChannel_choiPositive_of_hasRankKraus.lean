-- Prove2me | solution 1 for QuantumChannel.choiPositive_of_hasRankKraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:57.604504+00:00
-- url     : https://prove2.me/submissions/5850366b-dec8-4eca-8380-68a514b32b91

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_00.hex_4e.Thm_QuantumChannel_choiPositive_of_hasKraus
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
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankKraus b Φ → ChoiPositive b Φ :=
  choiPositive_of_hasKraus b Φ ∘
    hasKraus_of_hasRankKraus b Φ
end QuantumChannel
