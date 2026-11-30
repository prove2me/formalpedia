-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.prd_opnMap_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:13.887067+00:00
-- url     : https://prove2.me/submissions/a5ada4d1-02c4-4db2-86a6-c2772d118fa2

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {X' X : Scheme.{0}} {f f' : X' ⟶ X} (e : f = f') (U' : X'.Opens) (U : X.Opens)
    (h : U' ≤ f ⁻¹ᵁ U) (h' : U' ≤ f' ⁻¹ᵁ U) : opnMap f U' U h = opnMap f' U' U h' := by
  subst e; rfl
end LateralTheory.CohomologicalPurity.TubeCut
