-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.logAddTwoDivSelf_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:52.07523+00:00
-- url     : https://prove2.me/submissions/b46ef453-19a3-4fe7-9e46-a14af97c8b49

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_1b.hex_82.Thm_Formalism_MainNotions_TwistedPlaces_Sums_log_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution {u Y : ℝ} (hY : 1 ≤ Y) (hu : Y ≤ u) : frobeniusStickelbergerDetMulSigmaCube u ≤ frobeniusStickelbergerDetMulSigmaCube Y := by
  unfold frobeniusStickelbergerDetMulSigmaCube
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hl := Real.log_nonneg hY
  have hb := log_sub_le hY0 hu0
  have hd : (Real.log u - Real.log Y) * Y ≤ u - Y := by
    have := mul_le_mul_of_nonneg_right hb hY0.le
    have e : (u - Y) / Y * Y = u - Y := by field_simp
    linarith
  rw [div_le_div_iff₀ hu0 hY0]
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
end Formalism.MainNotions.TwistedPlaces.Sums
