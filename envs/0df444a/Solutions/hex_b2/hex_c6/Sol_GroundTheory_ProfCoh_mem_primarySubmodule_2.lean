-- Prove2me | solution 2 for GroundTheory.ProfCoh.mem_primarySubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:10.608468+00:00
-- url     : https://prove2.me/submissions/33d9398d-2f83-4aa1-bae8-4d22e3127def

import Mathlib
import Definitions.hex_4f.hex_9d.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_PrimaryComponentCohomologyEqBotOfScdpLt
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
attribute [-instance] ULift.module
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {k : Type u} [CommRing k]
omit [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (A : Rep.{u} k G) (p : ℕ) (a : A) :
    a ∈ primarySubmodule A p ↔ ∃ k : ℕ, p ^ k • a = 0 := by 
  exact Iff.rfl
