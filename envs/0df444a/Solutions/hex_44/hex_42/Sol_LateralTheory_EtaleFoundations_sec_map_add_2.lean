-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.sec_map_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:09.374482+00:00
-- url     : https://prove2.me/submissions/614c94ab-e137-4beb-ae3e-9023ec5af689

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
theorem solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
