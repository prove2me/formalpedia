-- Prove2me | solution 1 for Nikodym.Params.sum_two_pow_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:44:46.977168+00:00
-- url     : https://prove2.me/submissions/e809fe07-34ca-4217-b1e0-710a587288a0

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_62.hex_56.Thm_Nikodym_Params_sum_two_pow_pred

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - j) = 2 ^ i - 2 := by
  have hterm : ∀ j ∈ Ico 1 i, 2 ^ (i - j) = 2 * 2 ^ (i - 1 - j) := by
    intro j hj
    have : i - j = (i - 1 - j) + 1 := by
      have := (mem_Ico.1 hj).2
      omega
    rw [this, pow_succ, mul_comm]
  rw [sum_congr rfl hterm]
  rw [← mul_sum, sum_two_pow_pred hi, Nat.mul_sub, mul_one]
  congr 1
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi]
end Nikodym.Params
