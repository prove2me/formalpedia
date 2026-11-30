-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedKerPf.resMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:46.975688+00:00
-- url     : https://prove2.me/submissions/50cfcff7-c9cc-4cbe-aee4-e2f297b4442e

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.RedKerPf
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) :=
  (congrArg (fun f => (ModuleCat.Hom.hom f) x) (φ.hom.naturality g.op)).symm
end LateralTheory.KummerTheory.RedKerPf
