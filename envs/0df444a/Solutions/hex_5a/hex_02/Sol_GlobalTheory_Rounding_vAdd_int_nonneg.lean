-- Prove2me | solution 1 for GlobalTheory.Rounding.vAdd_int_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:53:37.016235+00:00
-- url     : https://prove2.me/submissions/4a8fadfb-9477-4112-9eb7-1d5018cbbf7d

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_42.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealRoundingRealExponentsBadPrimes
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_FlatLine_vla_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.Rounding
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.Rounding
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) : 0 ≤ vAdd w (x : K) := by
  rw [← vla_span hx w]; exact Nat.cast_nonneg _
end GlobalTheory.Rounding
