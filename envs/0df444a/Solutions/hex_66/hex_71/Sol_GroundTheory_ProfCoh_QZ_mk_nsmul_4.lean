-- Prove2me | solution 4 for GroundTheory.ProfCoh.QZ.mk_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:42.064661+00:00
-- url     : https://prove2.me/submissions/06a3a4c5-c131-446d-95bc-7172121db7ee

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
