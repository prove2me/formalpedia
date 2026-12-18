-- Prove2me | solution 1 for GlobalTheory.CountRowByName.row_counts_of_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:36:12.540552+00:00
-- url     : https://prove2.me/submissions/6bb0eb14-2bd7-48ea-afb2-3882ab9fea16

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_f8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowCountsOfLinkedTies
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowCountsOfLabels
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_7c.hex_f0.Thm_GlobalTheory_CountRow_row_counts_of_ties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.CountRowByName
namespace GlobalTheory.CountRowByName
theorem _root_.solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Lk : LkT Bundle), (Lg1 KP Q Q' fun S => RL.LabelCondition S Lk) → Lg1 KP Q Q' fun S => R1.CountsIrreducibilityConstants S Lk :=
  fun hSW _ _ _ Lk ⟨R, hR, h⟩ => ⟨R, hR, GlobalTheory.CountRow.row_counts_of_ties hSW _ Lk h⟩
end GlobalTheory.CountRowByName
