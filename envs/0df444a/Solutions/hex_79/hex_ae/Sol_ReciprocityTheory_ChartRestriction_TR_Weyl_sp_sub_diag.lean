-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_sub_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:42:35.69314+00:00
-- url     : https://prove2.me/submissions/b8e0b8f5-e58a-42ae-89e4-a2e508441e83

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA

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
theorem _root_.solution (ε : Fin n → Bool) (c : Bool) (t : Fin n → ℂ) :
    sp_sub ε c (diagonal t) = diagonal (t ∘ blk ε c) := by
  unfold sp_sub
  exact Matrix.submatrix_diagonal _ _ (sp_blk_inj ε c)
end ReciprocityTheory.ChartRestriction.TR.Weyl
