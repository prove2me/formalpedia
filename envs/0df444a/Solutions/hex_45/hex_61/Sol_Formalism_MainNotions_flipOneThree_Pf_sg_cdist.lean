-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sg_cdist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:21:49.058073+00:00
-- url     : https://prove2.me/submissions/15b25c46-8871-4e7e-9653-64b0719d5f9f

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (a b : Fin n') :
    cdist a b = if a.val ≤ b.val then b.val - a.val else b.val + n' - a.val := by
  have ha := a.isLt
  have hb := b.isLt
  unfold cdist
  split_ifs with h
  · rw [show b.val + n' - a.val = (b.val - a.val) + n' by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
end Formalism.MainNotions.flipOneThree.Pf
