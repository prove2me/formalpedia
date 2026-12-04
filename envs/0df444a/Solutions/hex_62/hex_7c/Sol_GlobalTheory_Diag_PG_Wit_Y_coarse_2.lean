-- Prove2me | solution 2 for GlobalTheory.Diag.PG.Wit.Y_coarse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:02.36128+00:00
-- url     : https://prove2.me/submissions/48acbd44-decd-4dd0-aa20-7779bdab815a

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution : P 1 ^ ((11 : ℝ) / 2) ≤ 64 :=
  (twoPow_rpow_le (n := 6) (by norm_num)).trans (by rw [charpoly_eq_of_isIso]; norm_num)
end GlobalTheory.Diag.PG.Wit
