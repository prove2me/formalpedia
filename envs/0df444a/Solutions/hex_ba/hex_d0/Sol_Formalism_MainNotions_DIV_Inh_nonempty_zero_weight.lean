-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_zero_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:36.617439+00:00
-- url     : https://prove2.me/submissions/7c6266b3-010e-4307-9a16-9d055200f66f

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (j : ℕ) : Nonempty (Formalism.MainNotions.WeightFamilies.Wt D j) :=
  ⟨{ aP := fun _ _ => 0, aM := fun _ _ => 0, aPlus_antitone := fun _ _ _ _ => le_rfl,
     aM_anti := fun _ _ _ _ => le_rfl, n := 0, n_even := ⟨0, rfl⟩ }⟩
end Formalism.MainNotions.DIV.Inh
