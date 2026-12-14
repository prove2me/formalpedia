-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:26.279659+00:00
-- url     : https://prove2.me/submissions/4d70f466-ff64-4ac4-82c5-53bd193820b2

import Mathlib
import Definitions.hex_5f.hex_a1.Def_GroundTheory_ProfiniteCohomology_DiscreteModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe w u v
variable {k : Type u} {G : Type v} [CommRing k] [Group G]
theorem solution {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (v : V) (g : G) : g ∈ stabilizer ρ v ↔ ρ g v = v := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
