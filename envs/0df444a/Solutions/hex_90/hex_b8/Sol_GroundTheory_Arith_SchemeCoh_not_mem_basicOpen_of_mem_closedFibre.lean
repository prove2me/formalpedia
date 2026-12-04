-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.not_mem_basicOpen_of_mem_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:41.833532+00:00
-- url     : https://prove2.me/submissions/78d700ac-e737-4c1c-b9a9-ce8a61bacab7

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_92.hex_c2.Thm_GroundTheory_Arith_SchemeCoh_mem_basicOpen_algebraMap_iff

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (X : Scheme.{u})
  [X.Over (Spec (.of A))]
variable {X}
omit [IsNoetherianRing A]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {x : X} (hx : x ∈ closedFibre (A := A) X) {a : A}
    (ha : a ∈ maximalIdeal A) : x ∉ X.basicOpen (algebraMap A Γ(X, ⊤) a) := by
  rw [mem_basicOpen_algebraMap_iff, not_not]
  have : (X ↘ Spec (.of A)).base x = closedPoint A := hx
  rw [this]
  exact ha
end GroundTheory.Arith.SchemeCoh
