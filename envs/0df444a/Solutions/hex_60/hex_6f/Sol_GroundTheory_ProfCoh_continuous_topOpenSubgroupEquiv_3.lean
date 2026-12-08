-- Prove2me | solution 3 for GroundTheory.ProfCoh.continuous_topOpenSubgroupEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:54.662046+00:00
-- url     : https://prove2.me/submissions/5f8be260-ed74-4b47-a001-645f5c63bb9f

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
theorem solution :
    Continuous (topOpenSubgroupEquiv (G := G)).toMonoidHom := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold toMonoidHom; first | fun_prop | continuity | measurability | simp_all | aesop)
