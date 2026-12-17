-- Prove2me | solution 1 for GlobalTheory.BlockPoint.SymPrim.half_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:51:21.778483+00:00
-- url     : https://prove2.me/submissions/e73ceceb-cdca-4be0-96e5-df03e9658868

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SymPrim
variable {κ : Type} [DecidableEq κ]
namespace GlobalTheory.BlockPoint.SymPrim
theorem _root_.solution : (C (1 / 2 : ℝ) : MvPolynomial κ ℝ) * 2 = 1 := by
  rw [← map_ofNat (C (R := ℝ) (σ := κ)) 2, ← C_mul]; norm_num
end GlobalTheory.BlockPoint.SymPrim
