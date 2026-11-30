-- Prove2me | solution 1 for GlobalTheory.RatRed.lunit_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:06:36.246124+00:00
-- url     : https://prove2.me/submissions/801a47f8-af9f-4348-b03e-65686eb255a9

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
import Theorems.hex_7f.hex_66.Thm_GlobalTheory_RatRed_lunit_inv
import Theorems.hex_7d.hex_e2.Thm_GlobalTheory_RatRed_lunit_pow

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
theorem _root_.solution {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℚ} (hr : LUnit ℓ r) (k : ℤ) : LUnit ℓ (r ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using lunit_pow hℓ hr n
  · simpa [zpow_neg] using lunit_inv (lunit_pow hℓ hr n)
end GlobalTheory.RatRed
