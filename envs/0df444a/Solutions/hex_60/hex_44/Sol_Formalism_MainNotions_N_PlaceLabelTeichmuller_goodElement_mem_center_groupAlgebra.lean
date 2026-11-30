-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.goodElement_mem_center_groupAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:34:48.691133+00:00
-- url     : https://prove2.me/submissions/4cf5bacc-b7d5-4e01-8050-cc0df2618b1e

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_6c.hex_38.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_eGood_central
import Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_ESer_central
import Theorems.hex_84.hex_4e.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_e0_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (a : MonoidAlgebra ℂ (G0g D.nd)) : D.ntypes.e0 * a = a * D.ntypes.e0 := by
  classical
  rw [e0_eq D]
  exact eGood_central _ _ (ESer_central D) a
end Formalism.MainNotions.N.PlaceLabelTeichmuller
