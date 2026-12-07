-- Prove2me | solution 2 for GroundTheory.ProfCoh.cochainOf_cochainsMap_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:54:31.675121+00:00
-- url     : https://prove2.me/submissions/4e5b2be9-8498-4985-a748-92d52f1d7eb3

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
theorem solution (f : A ⟶ B) {i : ℕ} (a : (cochainsComplex A).X i) :
    cochainOf B ((cochainsMap f).f i a) = fun σ => f.hom (cochainOf A a σ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
