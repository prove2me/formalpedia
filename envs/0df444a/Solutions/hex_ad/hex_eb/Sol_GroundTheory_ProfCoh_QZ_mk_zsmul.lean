-- Prove2me | solution 1 for GroundTheory.ProfCoh.QZ.mk_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T18:03:42.243761+00:00
-- url     : https://prove2.me/submissions/c780990d-306f-4275-88b7-feadc0544588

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
  unfold QZ.mk
  have h : ((n • q : ℚ) : AddCircle (1:ℚ)) = n • (q : AddCircle (1:ℚ)) :=
    QuotientAddGroup.mk_zsmul _ q n
  rw [h, map_zsmul]
