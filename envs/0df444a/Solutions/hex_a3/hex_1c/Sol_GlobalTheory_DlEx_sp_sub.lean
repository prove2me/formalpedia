-- Prove2me | solution 1 for GlobalTheory.DlEx.sp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:13:54.574244+00:00
-- url     : https://prove2.me/submissions/d301ca8d-bd7a-4c5f-b026-7061c97cc26f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_c0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePowStatement
import Definitions.hex_9d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGaussStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation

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
open GlobalTheory GlobalTheory.DlEx
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.DlEx
theorem _root_.solution {L : ℕ} {x y : HahnSeries ℚ Ω} (hx : Sp L x) (hy : Sp L y) : Sp L (x - y) := by
  intro r hr
  rw [HahnSeries.coeff_sub] at hr
  by_cases h : x.coeff r = 0
  · exact hy r (by intro h'; apply hr; rw [h, h', sub_zero])
  · exact hx r h
end GlobalTheory.DlEx
