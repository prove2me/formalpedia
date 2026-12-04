-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.formalK_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:58:34.403212+00:00
-- url     : https://prove2.me/submissions/a67bc1db-5f3d-4b9b-8998-baf919e721f3

import Mathlib
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_57.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalTower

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules) (q : ℕ)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : Antitone (formalK I F q) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨H.linearMap A (idealPowSucc I F (n + 1)) q x, ?_⟩
  change Sheaf.H.map.{u} (modulesAbMap (idealPowι I F (n + 1))) q
      (Sheaf.H.map.{u} (modulesAbMap (idealPowSucc I F (n + 1))) q x) =
    Sheaf.H.map.{u} (modulesAbMap (idealPowι I F (n + 1 + 1))) q x
  rw [← Sheaf.H.map_comp_apply, ← modulesAbMap_comp, idealPowSucc_ι]
end GroundTheory.Arith.SchemeCoh
