-- Prove2me | solution 2 for GroundTheory.ProfCoh.continuous_topOpenSubgroupEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:59.302152+00:00
-- url     : https://prove2.me/submissions/f39c99b8-2eb8-43a5-9e0d-6c5c5fbf4f03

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
