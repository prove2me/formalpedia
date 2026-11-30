-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:28:59.797551+00:00
-- url     : https://prove2.me/submissions/34b7d25d-f504-4621-9152-aa35562ca3aa

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution (h1 : LeafMono) (h2 : LeafPush) (h3 : LeafGood) (R : Type) [CommRing R] (F : Shv R) (P : Arrow Spc)
    (hP : Mono P.hom) : Good ((chains R).map P.hom) ((chains R).map (dbl.inl P)) ((chains R).map (dbl.inr P)) (res R F) :=
  h3 R _ _ _ _ (h1 R _ hP) (h2 R _ _ _ _ (IsPushout.of_hasPushout P.hom P.hom)) fun p => by
    unfold res; infer_instance
end LateralTheory.CohomologicalPurity.Bd
