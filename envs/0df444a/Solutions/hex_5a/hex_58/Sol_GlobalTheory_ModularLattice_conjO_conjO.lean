-- Prove2me | solution 1 for GlobalTheory.ModularLattice.conjO_conjO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:38.474006+00:00
-- url     : https://prove2.me/submissions/64353a0b-0a6f-4f78-b24b-885d4b306fe2

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ModularLattice
theorem _root_.solution {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) (o : 𝓞 E) : conjO σ (conjO σ o) = o :=
  RingOfIntegers.ext (hσ _)
end GlobalTheory.ModularLattice
