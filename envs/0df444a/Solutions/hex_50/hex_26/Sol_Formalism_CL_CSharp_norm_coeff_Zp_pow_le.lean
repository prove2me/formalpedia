-- Prove2me | solution 1 for Formalism.CL.CSharp.norm_coeff_Zp_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:07:36.702469+00:00
-- url     : https://prove2.me/submissions/f1a5a504-22fa-48df-8faf-20d50372e24c

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Theorems.hex_25.hex_87.Thm_Formalism_CL_CSharp_coeff_Zp_pow
import Theorems.hex_be.hex_cb.Thm_P2M_Formalism_CL_CSharp_norm_natCast_le_one__4e0b45b04ee2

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
open Formalism.CL.CSharp
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharp
theorem _root_.solution (n m : ℕ) (h : (p - 1) * n ≤ m) :
    ‖(Zp p ^ n).coeff m‖ ≤ (p : ℝ) ^ (m - (p - 1) * n) := by
  rw [coeff_Zp_pow, if_pos h]
  set i := m - (p - 1) * n with hi
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  by_cases hin : i ≤ n
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_neg, Padic.norm_p, inv_inv]
    have hsplit : (p : ℝ) ^ n = (p : ℝ) ^ i * (p : ℝ) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    have hc := norm_natCast_le_one' (p := p) (n.choose i)
    rw [hsplit, inv_pow]
    have hpi : (0 : ℝ) < (p : ℝ) ^ (n - i) := pow_pos hp0 _
    calc (p : ℝ) ^ i * (p : ℝ) ^ (n - i) * (((p : ℝ) ^ (n - i))⁻¹ * ‖(n.choose i : ℚ_[p])‖)
        = (p : ℝ) ^ i * ‖(n.choose i : ℚ_[p])‖ := by field_simp
      _ ≤ (p : ℝ) ^ i * 1 := by gcongr
      _ = (p : ℝ) ^ i := mul_one _
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, norm_zero]
    positivity
end Formalism.CL.CSharp
