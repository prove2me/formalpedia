-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restSumSpan_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:18.875534+00:00
-- url     : https://prove2.me/submissions/0676d9a1-d333-45d1-8001-3b40494779e8

import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
import Theorems.hex_c7.hex_21.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_span_SSZ_fin
import Theorems.hex_1e.hex_2d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_sum_gens_le
import Theorems.hex_3c.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gB_blockOK
import Theorems.hex_e5.hex_6f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : RestSumSpan C0 CE1 CE2 X := by
  classical
  intro aTop _ aPlus _ b _
  haveI := span_SSZ_fin C0 CE1 CE2 X aTop aPlus b
  have hr : 1 ≤ X.r := Nat.pos_of_ne_zero X.hm
  refine sum_gens_le X.p (gB C0 CE1 CE2 X aTop aPlus b) (gB_blockOK C0 CE1 CE2 X aTop aPlus b) hr
    (lv C0 CE1 CE2 X aTop b) (fun x hx => ?_)
  rw [lv_eq C0 CE1 CE2 X aTop aPlus b] at hx
  unfold levels at hx
  exact (Finset.mem_filter.1 hx).2
end Formalism.MainNotions.G.SymmetricFormBlocks
