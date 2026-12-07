-- Prove2me | solution 2 for GroundTheory.ProfCoh.isDiscreteRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:04.959789+00:00
-- url     : https://prove2.me/submissions/471fe7d3-ddba-43da-8d83-6f0b4813bfb9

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
variable [TopologicalSpace G]
theorem solution (A : Rep.{w} k G) : isDiscreteRep k G A ↔ IsDiscreteRep A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
