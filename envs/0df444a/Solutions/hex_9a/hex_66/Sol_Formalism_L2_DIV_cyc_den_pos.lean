-- Prove2me | solution 1 for Formalism.L2.DIV.cyc_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:13.651201+00:00
-- url     : https://prove2.me/submissions/706b0e59-9192-4ff5-acfb-bae3596c834e

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ)
namespace Formalism.L2.DIV
theorem _root_.solution (hl : 2 ≤ l) : 0 < 1 - (-1 : ℝ) ^ d * ((l : ℝ)⁻¹) ^ d := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hi0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have hi1 : (l : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hl'
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hp : ((l : ℝ)⁻¹) ^ d ≤ ((l : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one hi0 (by linarith) hd
  have hp0 : 0 ≤ ((l : ℝ)⁻¹) ^ d := pow_nonneg hi0 _
  rcases neg_one_pow_eq_or ℝ d with h | h <;> rw [h] <;> linarith
end Formalism.L2.DIV
