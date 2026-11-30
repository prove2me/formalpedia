-- Prove2me | solution 1 for Formalism.CL.CSharp.norm_coeff_Zp_pow_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:07.947133+00:00
-- url     : https://prove2.me/submissions/7b33e7cf-aca9-4e6a-98ab-46ef302f5fcd

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Theorems.hex_25.hex_87.Thm_Formalism_CL_CSharp_coeff_Zp_pow
import Theorems.hex_50.hex_26.Thm_Formalism_CL_CSharp_norm_coeff_Zp_pow_le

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
theorem _root_.solution (r n : ℕ) (hn : r < n) :
    ‖(Zp p ^ n).coeff (p * r)‖ ≤ (p : ℝ) ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_le
  by_cases h : (p - 1) * n ≤ p * r
  · refine (norm_coeff_Zp_pow_le n (p * r) h).trans ?_
    rw [← zpow_natCast]
    apply zpow_le_zpow_right₀ hp1
    have h2 : (p - 1) * r + r = p * r := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r hp.1.pos)]
    have h3 : (p - 1) * (r + 1) ≤ (p - 1) * n := Nat.mul_le_mul_left _ hn
    rw [Nat.mul_add, mul_one] at h3
    push_cast [h]
    omega
  · rw [coeff_Zp_pow, if_neg h, norm_zero]
    positivity
end Formalism.CL.CSharp
