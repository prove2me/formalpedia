-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.pa_sec_res_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:22.716001+00:00
-- url     : https://prove2.me/submissions/396a78df-e996-409d-898b-d5ee6d543e21

import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_ba.hex_ca.Def_Development_EtaleCohomology_TateTwists_TPaPrecompPf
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
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U)
    (x : Sec F U) : Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
