-- Prove2me | solution 1 for GlobalTheory.RatRed.lunit_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:09.585798+00:00
-- url     : https://prove2.me/submissions/f248c8bd-2aa0-4cc0-a39a-2dd2fb9df019

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
import Theorems.hex_43.hex_50.Thm_GlobalTheory_RatRed_lunit_one
import Theorems.hex_93.hex_98.Thm_GlobalTheory_RatRed_lunit_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RatRed
namespace GlobalTheory.RatRed
theorem _root_.solution {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℚ} (hr : LUnit ℓ r) (k : ℕ) : LUnit ℓ (r ^ k) := by
  induction k with
  | zero => simpa using lunit_one ℓ hℓ
  | succ k ih => rw [pow_succ]; exact lunit_mul hℓ ih hr
end GlobalTheory.RatRed
