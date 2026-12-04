-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.small_host_root_discriminant_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:19:24.595548+00:00
-- url     : https://prove2.me/submissions/8bc4be47-2d55-46ce-a024-b124c25c21a4

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd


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
theorem _root_.solution : H1.v ≤ 4096 := by
  have h := (factRd R0 H1).2.1
  have h1 : (H1.QS : ℝ) / 2 ≤ 8 := by show ((2 ^ (2 + 2) : ℕ) : ℝ) / 2 ≤ 8; norm_num
  have h2 : Real.sqrt ((H1.q : ℝ) * H1.d) ≤ 1024 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by show ((571 : ℕ) : ℝ) * ((599 : ℕ) : ℝ) ≤ _; norm_num⟩
  have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  unfold Host.v
  linarith
end GlobalTheory.Diag.PG.Wit
