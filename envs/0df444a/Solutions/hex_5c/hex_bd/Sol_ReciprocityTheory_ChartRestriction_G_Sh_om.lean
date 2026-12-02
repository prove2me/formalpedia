-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Sh.om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:08.436298+00:00
-- url     : https://prove2.me/submissions/c129e0fc-fe1f-4a09-bb01-3a5a5a472f0f

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_05.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
import Theorems.hex_83.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_Sh_omA
import Theorems.hex_c7.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Sh_omB
import Theorems.hex_c6.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Sh_omC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open ReciprocityTheory.PGsh
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Sh
theorem _root_.solution : OmStatement := ⟨omA, omB, omC⟩
end ReciprocityTheory.ChartRestriction.G.Sh
