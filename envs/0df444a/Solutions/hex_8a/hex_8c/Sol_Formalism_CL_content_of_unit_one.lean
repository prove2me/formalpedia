-- Prove2me | solution 1 for Formalism.CL.content_of_unit_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:40:30.897804+00:00
-- url     : https://prove2.me/submissions/dd0d6a65-293e-4a77-a65e-bb0bb94cd5a7

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_21.hex_ce.Thm_Formalism_CL_one_le_p_real
import Theorems.hex_b6.hex_e7.Thm_Formalism_CL_coeff_uu
import Theorems.hex_98.hex_78.Thm_Formalism_CL_phiIter_one
import Theorems.hex_44.hex_52.Thm_Formalism_CL_coeff_phiPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution : Content p 1 (uu p 1) := by
  have hp2 := hp.out.two_le
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro j
  rw [coeff_uu, phiIter_one, coeff_phiPoly, pow_one]
  by_cases h1 : j = p
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega), h1, Nat.div_self (by omega)]
    simp [norm_inv, Padic.norm_p]
  · rw [if_neg h1]
    have hle : (1 : ℝ) ≤ (p : ℝ) ^ (j / p) := one_le_pow₀ one_le_p_real
    by_cases h2 : j = p - 1
    · rw [if_pos h2, if_neg (by omega)]
      have : (p : ℚ_[p])⁻¹ * (0 - (p : ℚ_[p]) * 1 + 0) = -1 := by
        rw [mul_one, zero_sub, add_zero, mul_neg, inv_mul_cancel₀ hp0]
      rw [this, norm_neg, norm_one]; exact hle
    · rw [if_neg h2]
      by_cases h3 : j = 0
      · rw [if_pos h3]
        have : (p : ℚ_[p])⁻¹ * (0 - (p : ℚ_[p]) * 0 + p) = 1 := by
          rw [mul_zero, sub_zero, zero_add, inv_mul_cancel₀ hp0]
        rw [this, norm_one]; exact hle
      · rw [if_neg h3]; simp
end Formalism.CL
