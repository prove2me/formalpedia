-- Prove2me | solution 2 for GroundTheory.GroupCoh.smul_smul_neg_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:58:59.018641+00:00
-- url     : https://prove2.me/submissions/b93e2db0-fb0c-4ed4-8eff-306f056ea004

import Mathlib
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory groupCohomology
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [Fintype G]
theorem solution {M : ModuleCat.{u} k} (c : k) (x : M) : c • (c • -x) = -(c • (c • x)) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
