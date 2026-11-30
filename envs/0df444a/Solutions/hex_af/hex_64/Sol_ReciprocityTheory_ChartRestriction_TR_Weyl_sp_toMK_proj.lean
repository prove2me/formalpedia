-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_toMK_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:30.941823+00:00
-- url     : https://prove2.me/submissions/e04cd5bd-a5d9-44ef-9898-9e5dbd56a9a4

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
import Theorems.hex_46.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_HW_toMK_torepK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution (ε : Fin n → Bool) (c : Bool) (k : KG ε) :
    toMK (sp_proj ε c k) = sp_sub ε c (toMK k) := by
  exact toMK_torepK _ _
end ReciprocityTheory.ChartRestriction.TR.Weyl
