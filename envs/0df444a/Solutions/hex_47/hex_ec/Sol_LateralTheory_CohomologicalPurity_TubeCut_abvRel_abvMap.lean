-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.abvRel_abvMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:52.00776+00:00
-- url     : https://prove2.me/submissions/e86b02ed-db24-4ebf-92d3-d5b4cba34bdd

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
attribute [instance] Sys.ord
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) {E' E : Spc} (a : E' ⟶ E) (π' : E' ⟶ sch.obj X) (π : E ⟶ sch.obj X)
    (h : a ≫ π = π') : abvRel U a π' π h ≫ abvMap U π = abvMap U π' :=
  Arrow.hom_ext _ _ ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) h
end LateralTheory.CohomologicalPurity.TubeCut
