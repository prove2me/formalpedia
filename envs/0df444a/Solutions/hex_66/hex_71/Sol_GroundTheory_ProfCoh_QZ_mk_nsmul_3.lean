-- Prove2me | solution 3 for GroundTheory.ProfCoh.QZ.mk_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:49.166206+00:00
-- url     : https://prove2.me/submissions/b62b1c1a-7dd1-4acc-88e0-28c9f83f6299

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.QZ
theorem solution (n : ℕ) (q : ℚ) : mk (n • q) = n • mk q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
