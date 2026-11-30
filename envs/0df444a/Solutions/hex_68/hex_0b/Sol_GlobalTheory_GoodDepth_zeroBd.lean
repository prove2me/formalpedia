-- Prove2me | solution 1 for GlobalTheory.GoodDepth.zeroBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:29.068152+00:00
-- url     : https://prove2.me/submissions/48f95053-f038-4fc9-9352-be6bdce86b10

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCutIntoBoundedGroupsFinset
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimePackagesDepthNonpos
import Theorems.hex_82.hex_db.Thm_GlobalTheory_GoodDepth_Zero_zero_of_pkg
import Theorems.hex_fd.hex_be.Thm_GlobalTheory_GoodDepth_Zero_zero_of_pkgC
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_T_monomialBlock_supply_both_typings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV
open scoped BigOperators
namespace GlobalTheory.GoodDepth
theorem _root_.solution : GlobalTheory.GoodDepth.ZeroBd :=
  ⟨fun P l Pk => GlobalTheory.GoodDepth.Zero.zero_of_pkg GlobalTheory.T.monomialBlock_supply_both_typings.2 P l Pk,
    fun P l Pk => GlobalTheory.GoodDepth.Zero.zero_of_pkgC GlobalTheory.T.monomialBlock_supply_both_typings.2 P l Pk⟩
end GlobalTheory.GoodDepth
