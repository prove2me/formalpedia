-- Prove2me | solution 1 for GlobalTheory.InterpCurv.weightProfile_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:56.573363+00:00
-- url     : https://prove2.me/submissions/b2ddab98-6ed6-4a2f-8e21-0b3a44902636

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution (χ : ℝ → ℝ) (κ L t u : ℝ) :
    weightProfile χ κ L t u = t * (χ (u / L) * logisticFactor κ L u) := by
  rw [weightProfile, logisticFactor, mul_one_div]
end GlobalTheory.InterpCurv
