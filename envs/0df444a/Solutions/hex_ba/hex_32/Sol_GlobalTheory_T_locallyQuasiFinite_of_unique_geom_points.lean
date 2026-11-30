-- Prove2me | solution 1 for GlobalTheory.T.locallyQuasiFinite_of_unique_geom_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:43.17896+00:00
-- url     : https://prove2.me/submissions/7b020e42-ea9a-4461-801d-73667806d0a0

import Mathlib
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPoints
import Mathlib
import Definitions.hex_8b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPointsStatement
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_locallyQuasiFinite_of_bijective_geometric_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X T : Scheme.{0}) (f : X ⟶ T), LocallyOfFiniteType f → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T), ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → LocallyQuasiFinite f := by
  first | exact @GlobalTheory.locallyQuasiFinite_of_bijective_geometric_points | exact GlobalTheory.locallyQuasiFinite_of_bijective_geometric_points | (intros; apply GlobalTheory.locallyQuasiFinite_of_bijective_geometric_points <;> assumption)
end _root_.GlobalTheory.T
