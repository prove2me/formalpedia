-- Prove2me | solution 1 for GlobalTheory.CasimirOrder.gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:04.015801+00:00
-- url     : https://prove2.me/submissions/58909bfd-c207-419e-a395-57494116f5c9

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]
variable {r : ℕ}
namespace GlobalTheory.CasimirOrder
theorem _root_.solution (x : Fin r → O) (s : O →+ O) (φ : O →+ ℤ) :
    gram x s φ = Matrix.of fun i j => form s φ (x i) (x j) := rfl
end GlobalTheory.CasimirOrder
