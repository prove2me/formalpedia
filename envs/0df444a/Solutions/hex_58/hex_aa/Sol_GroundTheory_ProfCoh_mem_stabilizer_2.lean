-- Prove2me | solution 2 for GroundTheory.ProfCoh.mem_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:22.469318+00:00
-- url     : https://prove2.me/submissions/c3aaaae3-6458-4de5-bd88-17e1c067eaf5

import Mathlib
import Definitions.hex_5f.hex_a1.Def_GroundTheory_ProfiniteCohomology_DiscreteModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
