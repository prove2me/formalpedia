-- Prove2me | solution 1 for GlobalTheory.CatH.DSq.term_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:07.161267+00:00
-- url     : https://prove2.me/submissions/82100c5d-3126-42c4-a5d9-80b563cf2eaa

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory
universe v u
open GlobalTheory GlobalTheory.CatH GlobalTheory.CatH.DSq
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{0} R)
namespace GlobalTheory.CatH.DSq
theorem _root_.solution {n : ℕ} (s : ComposableArrows C (n + 2)) (f : Cn F n) {g g' : Fin (n + 1) → Fin (n + 3)}
    (hg : Monotone g) (hg' : Monotone g') (h : g = g') : term F s f g hg = term F s f g' hg' := by
  subst h; rfl
end GlobalTheory.CatH.DSq
