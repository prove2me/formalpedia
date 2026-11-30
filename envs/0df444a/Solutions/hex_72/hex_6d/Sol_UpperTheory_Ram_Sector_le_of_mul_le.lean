-- Prove2me | solution 1 for UpperTheory.Ram.Sector.le_of_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:14.715194+00:00
-- url     : https://prove2.me/submissions/4651df2d-7ab4-4c58-8bef-5919d2ae4546

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
namespace UpperTheory.Ram.Sector
theorem _root_.solution {w N : ℕ} (hw : w ≤ 2 ^ N) {a M : ENNReal}
    (h : ENNReal.ofReal ((1 / 16 : ℝ) ^ N) * a ≤ w * M) : ENNReal.ofReal ((1 / 32 : ℝ) ^ N) * a ≤ M := by
  have e : ENNReal.ofReal ((1 / 16 : ℝ) ^ N) = (2 ^ N : ℕ) * ENNReal.ofReal ((1 / 32 : ℝ) ^ N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [← mul_pow]
    norm_num
  have h2 : ((2 ^ N : ℕ) : ENNReal) * (ENNReal.ofReal ((1 / 32 : ℝ) ^ N) * a) ≤ ((2 ^ N : ℕ) : ENNReal) * M := by
    rw [← mul_assoc, ← e]
    exact h.trans (by gcongr)
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).1 h2
end UpperTheory.Ram.Sector
