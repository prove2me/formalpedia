-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_injectiveSequenceMap____0f32a8bce266
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:31.147417+00:00
-- url     : https://prove2.me/submissions/642a9133-7980-450c-83bd-be2408ceff64

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}}
variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (φ : F ⟶ G) : (injectiveSequenceMap φ).τ₁ = φ := rfl
end GroundTheory.Arith.SchemeCoh
