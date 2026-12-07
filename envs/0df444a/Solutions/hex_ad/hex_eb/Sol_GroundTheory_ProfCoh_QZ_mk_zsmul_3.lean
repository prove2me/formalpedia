-- Prove2me | solution 3 for GroundTheory.ProfCoh.QZ.mk_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:49.368049+00:00
-- url     : https://prove2.me/submissions/c491c50d-8435-4a5b-96a5-80eb72035fdf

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
theorem solution (n : ℤ) (q : ℚ) : mk (n • q) = n • mk q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
