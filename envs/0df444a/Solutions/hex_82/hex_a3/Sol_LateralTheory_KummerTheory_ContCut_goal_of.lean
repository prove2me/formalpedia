-- Prove2me | solution 1 for LateralTheory.KummerTheory.ContCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:22:34.382137+00:00
-- url     : https://prove2.me/submissions/1c292191-5864-45ff-ae7f-fef4c2368bc1

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.ContCut
theorem _root_.solution (h5 : Five) (hI : Ind) (hB : BC) (hM : MVnat) (hA : Aff) : Cont := by
  intro _ b1 q _ X R p _ _ hq J _ _ D c hc u hu v hv n i
  let D' : J ⥤ Under R :=
    { obj := fun j => Under.mk (u j)
      map := fun f => Under.homMk (D.map f) (hu f)
      map_id := fun j => by ext1; exact D.map_id j
      map_comp := fun f g => by ext1; exact D.map_comp f g }
  let c' : Cocone D' :=
    { pt := Under.mk v
      ι := { app := fun j => Under.homMk (c.ι.app j) (hv j)
             naturality := fun j k f => by ext1; exact c.ι.naturality f } }
  have hc' : IsColimit ((Under.forget R).mapCocone c') := hc
  have key : ∀ n, Lim (bc p ⋙ Hf (tw q i) n) c' := by
    refine hI R (fun X p => ∀ n, Lim (bc p ⋙ Hf (tw q i) n) c') (fun X _ p n => hA b1 q p hq c' hc' n i) ?_ X p
    intro W U V X a b f g p h hU hV hW
    have eb : b ≫ g ≫ p = a ≫ f ≫ p := by rw [← Category.assoc, ← h.2.2.1.w, Category.assoc]
    exact h5 _ _ _ _ (hM _ (tw q i) _ _ _ _ (bcNat f p _ rfl) (bcNat g p _ rfl) (bcNat a _ _ rfl) (bcNat b _ _ eb)
      fun k => hB k.hom a b f g p _ _ _ rfl eb rfl rfl h) c' hU hV hW
  exact key n
end LateralTheory.KummerTheory.ContCut
