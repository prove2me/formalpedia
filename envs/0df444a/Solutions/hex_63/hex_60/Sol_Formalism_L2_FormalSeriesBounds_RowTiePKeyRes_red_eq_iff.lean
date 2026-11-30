-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.red_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:41:09.362367+00:00
-- url     : https://prove2.me/submissions/a47ed382-01f9-48c9-bf33-7f5901454c41

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {C : Type} [Field C] (V : VF C)
variable {V}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution {O : Type} [CommRing O] (f g : O →+* C) (hf : ∀ x, V.Ge 0 (f x)) (hg : ∀ x, V.Ge 0 (g x))
    (x y : O) : red f hf x = red g hg y ↔ V.MM (f x - g y) := by
  unfold red
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq]
  exact Iff.rfl
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
