-- Prove2me | solution 1 for Nikodym.Params.D_mul_Q_sq_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:16:02.399009+00:00
-- url     : https://prove2.me/submissions/23648b47-7e8e-42e8-9c7c-601abf4dfc58

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_16.hex_a0.Thm_Nikodym_Params_D_mul_Q_sq_pow_two_pow

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ n ≤ q := by
  have hpow := D_mul_Q_sq_pow_two_pow hn hq hi
  have : ((D n q i * Q n q i ^ 2) ^ n) ^ (2 ^ i) ≤ q ^ (2 ^ i) := by
    rwa [← pow_mul]
  exact (Nat.pow_le_pow_iff_left (pow_ne_zero _ two_ne_zero)).1 this
end Nikodym.Params
