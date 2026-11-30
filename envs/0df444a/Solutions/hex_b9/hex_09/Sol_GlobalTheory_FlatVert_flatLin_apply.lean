-- Prove2me | solution 1 for GlobalTheory.FlatVert.flatLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:11.091271+00:00
-- url     : https://prove2.me/submissions/0a55e5fb-dfe3-4e56-ac54-7e82fefc55a4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.FlatVert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatVert
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    flatLin τ z = flatOf τ z := rfl
end GlobalTheory.FlatVert
