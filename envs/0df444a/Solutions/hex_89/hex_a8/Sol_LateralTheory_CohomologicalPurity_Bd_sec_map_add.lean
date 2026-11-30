-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.sec_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:33:02.776991+00:00
-- url     : https://prove2.me/submissions/226a2cab-73ae-46e1-b377-751798ad8b8e

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_c1.hex_14.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgHomPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (a b : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (a + b) x = Sec.map a x + Sec.map b x := rfl
end LateralTheory.CohomologicalPurity.Bd
