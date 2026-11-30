-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.bp_e_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:56:41.895119+00:00
-- url     : https://prove2.me/submissions/68ef1173-b718-4d33-9493-ce954c526dc2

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
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (r : Fin (cnt ε true)) :
    bp_e ε (Sum.inl r) = blk ε true r := rfl
end ReciprocityTheory.ChartRestriction.TR.Weyl
