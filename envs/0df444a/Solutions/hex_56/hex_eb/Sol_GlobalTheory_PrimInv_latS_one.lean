-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:33.058386+00:00
-- url     : https://prove2.me/submissions/94da5b4d-6a1f-4711-b06e-f3ebd34b0586

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {L : ℕ}
namespace GlobalTheory.PrimInv
theorem _root_.solution : LatS L (1 : HahnSeries ℚ Ω) := by
  intro r hr
  rw [HahnSeries.coeff_one] at hr
  split_ifs at hr with h
  · exact ⟨0, by simp [h]⟩
  · exact absurd rfl hr
end GlobalTheory.PrimInv
