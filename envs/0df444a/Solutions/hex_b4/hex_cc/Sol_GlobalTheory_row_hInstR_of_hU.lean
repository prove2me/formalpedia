-- Prove2me | solution 1 for GlobalTheory.row_hInstR_of_hU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:58.382518+00:00
-- url     : https://prove2.me/submissions/646ed78d-fde4-4765-a93d-bb75d8a21f9f

import Definitions.hex_5c.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DivisionSecondComplementAtConstructedPoints
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_df.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeSignatureIndepAndClassNumberItemsStatement
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowHInstROfHU
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_8e.hex_10.Thm_GlobalTheory_T_volume_signature_indep_and_classNumberItems


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (hU : ∀ D : D7, MassRatioUnderVolume D) : ∀ (Bd : BdT) (Q : V4.Slot) (Lk : LkT Bd), ClassTwoEntries.InstanceRankAtConstructedPoints Q Lk :=
  fun _ Q Lk => Row0.row (Row0.of_all (Q := Q) fun _ => by
    intro eps Fm _ x _ i
    exact GlobalTheory.T.volume_signature_indep_and_classNumberItems hU (Fm.D x i)) Lk
end GlobalTheory
