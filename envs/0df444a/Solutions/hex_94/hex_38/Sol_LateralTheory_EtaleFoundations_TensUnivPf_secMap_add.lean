-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensUnivPf.secMap_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:45.982709+00:00
-- url     : https://prove2.me/submissions/4bab074c-cecd-478f-917b-06ec8de199cd

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivPf
namespace LateralTheory.EtaleFoundations.TensUnivPf
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (a b : Sec F U) :
    Sec.map φ (a + b) = Sec.map φ a + Sec.map φ b := map_add _ a b
end LateralTheory.EtaleFoundations.TensUnivPf
