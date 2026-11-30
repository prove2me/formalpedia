-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.sec_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:16.396495+00:00
-- url     : https://prove2.me/submissions/4add9b1a-cb46-4158-9745-a4c5762d6ab8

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
theorem _root_.solution {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := rfl
end LateralTheory.EtaleFoundations
