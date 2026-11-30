-- Prove2me | solution 1 for LateralTheory.KummerTheory.FlasquePf.ofSec_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:16.301132+00:00
-- url     : https://prove2.me/submissions/3a44736a-72c5-462a-95a2-bcbc2cb9238e

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.FlasquePf
theorem _root_.solution (G : Shv R) {W : Scheme.{0}} (t : Sec G W) :
    ((ofSec G t).hom.app (op W)).hom (freeGen R (yoneda.obj W) W (𝟙 W)) = t := by
  have h : toSheafify Scheme.etaleTopology ((freeP R).obj (yoneda.obj W)) ≫ (ofSec G t).hom = toG G t :=
    toSheafify_sheafifyLift _ _ _
  have h2 : ((ofSec G t).hom.app (op W)).hom (((toSheafify Scheme.etaleTopology ((freeP R).obj (yoneda.obj W))).app
      (op W)).hom (ModuleCat.freeMk (ULift.up (𝟙 W)))) = ((toG G t).app (op W)).hom (ModuleCat.freeMk (ULift.up (𝟙 W))) := by
    rw [← h]; rfl
  unfold freeGen
  rw [h2]
  change (ModuleCat.freeDesc _ (ModuleCat.freeMk _)) = t
  refine (ModuleCat.freeDesc_apply _ _).trans ?_
  change (G.obj.map (𝟙 (op W))).hom t = t
  rw [CategoryTheory.Functor.map_id]
  rfl
end LateralTheory.KummerTheory.FlasquePf
