-- Prove2me | solution 1 for GlobalTheory.cuspidalMirabolic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:50.689109+00:00
-- url     : https://prove2.me/submissions/17696fff-cb80-41dc-a961-12f3d6ac9a6b

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_a6.hex_90.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalMirabolic
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalMirabolicHolds
import Theorems.hex_df.hex_17.Thm_CompanionTheory_Mirab_cuspidalMirabolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.CuspidalMirabolic :=
  CompanionTheory.Mirab.cuspidalMirabolic
end GlobalTheory
