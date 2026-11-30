-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sgTop_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:27.088792+00:00
-- url     : https://prove2.me/submissions/198cc33e-9dcd-4a73-803b-d50b4184db8e

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Theorems.hex_03.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_pos_inj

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
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Function.Injective (sgTop TT j) := by
  rintro (_ | i) (_ | i') h
  · rfl
  · exfalso
    have h' : segNext TT j = segPos TT j i' := congrArg Subtype.val h
    have e := (sg_next_mem TT j).2
    rw [h'] at e
    exact (sg_pos_spec TT j i').2.1 e
  · exfalso
    have h' : segPos TT j i = segNext TT j := congrArg Subtype.val h
    have e := (sg_next_mem TT j).2
    rw [← h'] at e
    exact (sg_pos_spec TT j i).2.1 e
  · exact congrArg some (sg_pos_inj TT j (congrArg Subtype.val h))
end Formalism.MainNotions.flipOneThree.Pf
