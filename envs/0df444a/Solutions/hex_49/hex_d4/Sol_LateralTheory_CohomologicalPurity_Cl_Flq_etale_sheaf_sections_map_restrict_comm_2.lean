-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_map_restrict_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:24.694218+00:00
-- url     : https://prove2.me/submissions/4c232360-59fc-48b9-9064-fd897c884f2b

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6b.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTopPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {Y Z : Scheme.{0}} (f : Y ⟶ Z) (a : Sec F Z) :
    Sec.map φ (Sec.res f a) = Sec.res f (Sec.map φ a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
