-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.bp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:35:10.442793+00:00
-- url     : https://prove2.me/submissions/7cd111ac-edc1-4f75-b3b0-4f3f58c6c753

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
import Theorems.hex_be.hex_6f.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_prod_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {M : Type*} [CommMonoid M] {n : ℕ} (ε : Fin n → Bool) (F : Fin n → M) :
    ∏ i, F i = (∏ r, F (blk ε true r)) * ∏ r, F (blk ε false r) := by
  rw [← bp_prod_blk ε true F, ← bp_prod_blk ε false F,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => ε i = true)]
  congr 2
  ext i
  simp
end ReciprocityTheory.ChartRestriction.TR.Weyl
