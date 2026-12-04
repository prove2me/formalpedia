-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.supportedIn_fibreQuot_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:08:09.552337+00:00
-- url     : https://prove2.me/submissions/7907c6be-57bb-494c-9665-899bf58cb503

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_5b.hex_42.Thm_GroundTheory_Arith_SchemeCoh_exists_mem_basicOpen_of_not_mem_closedFibre
import Theorems.hex_87.hex_99.Thm_GroundTheory_Arith_SchemeCoh_eq_zero_of_isAffineOpen_le_basicOpen
import Theorems.hex_25.hex_cc.Thm_GroundTheory_Arith_SchemeCoh_sheaf_eq_of_locally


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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) :
    Scheme.Modules.SupportedIn (fibreQuot A X n) (closedFibre (A := A) X) := by
  intro U hU s
  apply sheaf_eq_of_locally (modulesAb (fibreQuot A X n)) s 0
  intro x hxU
  have hx : x ∉ closedFibre (A := A) X := fun h => Set.disjoint_left.1 hU hxU h
  obtain ⟨a, ha, hxa⟩ := exists_mem_basicOpen_of_not_mem_closedFibre hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hxU hxa) (U ⊓ X.basicOpen (algebraMap A Γ(X, ⊤) a)).2
  have hVU : V ≤ U := fun y hy => (hVle hy).1
  refine ⟨V, hVU, hxV, ?_⟩
  rw [map_zero]
  exact eq_zero_of_isAffineOpen_le_basicOpen hV ha (fun y hy => (hVle hy).2) n _
end GroundTheory.Arith.SchemeCoh
