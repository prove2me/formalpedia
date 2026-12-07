-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.TR.Weyl.bp_e_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:38.873497+00:00
-- url     : https://prove2.me/submissions/897b1a8c-3b62-4646-a04f-3a2720ef5974

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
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
theorem solution {n : ℕ} (ε : Fin n → Bool) (r : Fin (cnt ε false)) :
    bp_e ε (Sum.inr r) = blk ε false r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
