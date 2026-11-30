-- Prove2me | solution 1 for LateralTheory.KummerTheory.FlasquePf.freeGen_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:37.176376+00:00
-- url     : https://prove2.me/submissions/bae21ea2-1842-45da-bcb3-807b8485a666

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
theorem _root_.solution {P Q : PSh} (m : P ⟶ Q) {V : Scheme.{0}} (x : P.obj (op V)) :
    (((free R).map m).hom.app (op V)).hom (freeGen R P V x) = freeGen R Q V (m.app _ x) := by
  unfold freeGen
  calc _ = ((toSheafify Scheme.etaleTopology ((freeP R).obj P) ≫ sheafifyMap Scheme.etaleTopology ((freeP R).map m)).app
        (op V)).hom (ModuleCat.freeMk (ULift.up x)) := rfl
    _ = (((freeP R).map m ≫ toSheafify Scheme.etaleTopology ((freeP R).obj Q)).app (op V)).hom
        (ModuleCat.freeMk (ULift.up x)) := by rw [toSheafify_naturality]
    _ = _ := by
      change ((toSheafify Scheme.etaleTopology ((freeP R).obj Q)).app (op V)).hom
        ((ModuleCat.free _).map _ (ModuleCat.freeMk _)) = _
      exact congrArg (fun y => ((toSheafify Scheme.etaleTopology ((freeP R).obj Q)).app (op V)).hom y)
        (ModuleCat.free_map_apply _ _)
end LateralTheory.KummerTheory.FlasquePf
