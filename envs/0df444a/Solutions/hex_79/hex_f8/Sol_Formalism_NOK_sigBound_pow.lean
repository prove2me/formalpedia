-- Prove2me | solution 1 for Formalism.NOK.sigBound_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:45.9938+00:00
-- url     : https://prove2.me/submissions/9db6aafe-de91-43f6-94a1-f2802a3d1dd4

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution (L a : ℝ) (k : ℕ) (hL : 3 ≤ L) (ha : a = L - 1) :
    L * a ^ (k + 2) ≤ 3 / 2 * L ^ k * a ^ 3 := by
  have ha2 : 2 ≤ a := by linarith
  rcases k with _ | k
  · simp only [pow_zero, zero_add, mul_one]
    have : 0 ≤ a ^ 2 := by positivity
    nlinarith
  · have h1 : a ^ k ≤ L ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h3 : 0 < a ^ 3 := by positivity
    have hLp : 0 < L := by linarith
    have e1 : L * a ^ (k + 1 + 2) = L * a ^ k * a ^ 3 := by ring
    have e2 : 3 / 2 * L ^ (k + 1) * a ^ 3 = 3 / 2 * L * L ^ k * a ^ 3 := by ring
    rw [e1, e2]
    have h4 : L * a ^ k * a ^ 3 ≤ L * L ^ k * a ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ h3.le
      exact mul_le_mul_of_nonneg_left h1 hLp.le
    have h5 : 0 ≤ L * L ^ k * a ^ 3 := by positivity
    nlinarith
end Formalism.NOK
