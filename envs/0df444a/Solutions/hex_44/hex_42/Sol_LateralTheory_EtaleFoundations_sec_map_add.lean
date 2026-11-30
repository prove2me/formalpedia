-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.sec_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:48.801758+00:00
-- url     : https://prove2.me/submissions/41cd7c89-b639-46c7-aded-c6bf217a6d83

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := LinearMap.map_add _ _ _
end LateralTheory.EtaleFoundations
