-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_hsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:33.225096+00:00
-- url     : https://prove2.me/submissions/1bfda766-4eee-4de4-8294-28376cb7873b

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_00.hex_0a.Thm_GlobalTheory_PrimInv_latS_pow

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
theorem _root_.solution {X : HahnSeries ℚ Ω} (hX : 0 < X.orderTop) (h : LatS L X) :
    LatS L (HahnSeries.SummableFamily.powers X).hsum := by
  intro r hr
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum] at hr
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hX] at hk
  exact latS_pow h k r hk
end GlobalTheory.PrimInv
