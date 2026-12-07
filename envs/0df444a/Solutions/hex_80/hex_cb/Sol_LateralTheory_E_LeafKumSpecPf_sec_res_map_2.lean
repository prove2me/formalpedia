-- Prove2me | solution 2 for LateralTheory.E.LeafKumSpecPf.sec_res_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:27.382022+00:00
-- url     : https://prove2.me/submissions/46d0c73c-e009-458c-ad8b-637c378a6667

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_ed.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumSpecPf
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
