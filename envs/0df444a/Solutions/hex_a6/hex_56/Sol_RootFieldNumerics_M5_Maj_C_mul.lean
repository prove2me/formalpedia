-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:47.795827+00:00
-- url     : https://prove2.me/submissions/155f2e66-2879-4695-88f9-58d855ebe851

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
namespace Maj
theorem _root_.solution {f : Polynomial ℝ} {c A : ℝ} (hf : Maj f c A) (r : ℝ) (hr : 0 ≤ r) : Maj (C r * f) (r * c) A := by
  intro s
  rw [coeff_C_mul, abs_mul, abs_of_nonneg hr, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hf s) hr
end Maj
end RootFieldNumerics.M5
