-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model.log_le_of_le_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:07:48.319482+00:00
-- url     : https://prove2.me/submissions/2e488ed9-4abc-480b-955c-20609208e5d9

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_99.hex_b0.Thm_GlobalTheory_Diag_PG_Model_twoPow_le_exp
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_exp
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Model
theorem _root_.solution {n : ℕ} {y : ℝ} (hy : 0 < y) (h : y ≤ P n) : Real.log y ≤ n := by
  rw [Real.log_le_iff_le_exp hy]; exact h.trans (twoPow_le_exp le_rfl)
end GlobalTheory.Diag.PG.Model
