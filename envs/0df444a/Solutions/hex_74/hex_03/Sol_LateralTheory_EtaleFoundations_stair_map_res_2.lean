-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.stair_map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:25.695269+00:00
-- url     : https://prove2.me/submissions/ee839320-f61d-428b-bca0-8b1c6daffacc

import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
import Definitions.hex_04.hex_cf.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexLocallyExactOfLiftedSections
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
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (y : Sec F U) :
    Sec.map φ (Sec.res g y) = Sec.res g (Sec.map φ y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
