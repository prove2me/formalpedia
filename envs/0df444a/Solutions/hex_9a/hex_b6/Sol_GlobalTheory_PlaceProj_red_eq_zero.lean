-- Prove2me | solution 1 for GlobalTheory.PlaceProj.red_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:24:37.886838+00:00
-- url     : https://prove2.me/submissions/a2daeb11-a241-44ee-9f68-241aff6ed674

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace GlobalTheory.PlaceProj
theorem _root_.solution {ψ : O →+* C} (hψ : ∀ x, V.Ge 0 (ψ x)) (x : O) :
    red ψ hψ x = 0 ↔ V.MM (ψ x) := Ideal.Quotient.eq_zero_iff_mem
end GlobalTheory.PlaceProj
