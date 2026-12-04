-- Prove2me | solution 1 for GlobalTheory.FieldPair.not_dominates_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:42.1787+00:00
-- url     : https://prove2.me/submissions/02b4b70d-425c-44ea-8518-86fe2605c8c4

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
theorem _root_.solution (ρ : K →+* L) {O : Subring K} {f : K} (hf : NonUnit O f) (h0 : f ≠ 0) :
    ¬ Dominates ρ ⊤ O := fun h => by
  rcases ((h f hf.1).2 hf).2 with e | e
  · exact h0 ((map_eq_zero ρ).1 e)
  · exact e trivial
end GlobalTheory.FieldPair
