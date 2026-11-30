-- Prove2me | solution 1 for Formalism.CL.CSharp.coeff_Zp_pow_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:47:26.9939+00:00
-- url     : https://prove2.me/submissions/a81b7c60-ba0a-434b-a745-8e34b8e73518

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Theorems.hex_25.hex_87.Thm_Formalism_CL_CSharp_coeff_Zp_pow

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
theorem _root_.solution (r : ℕ) : (Zp p ^ r).coeff (p * r) = (p : ℚ_[p])⁻¹ ^ r := by
  have h2 : (p - 1) * r + r = p * r := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r hp.1.pos)]
  rw [coeff_Zp_pow, if_pos (by omega)]
  have h3 : p * r - (p - 1) * r = r := by omega
  rw [h3, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
end Formalism.CL.CSharp
