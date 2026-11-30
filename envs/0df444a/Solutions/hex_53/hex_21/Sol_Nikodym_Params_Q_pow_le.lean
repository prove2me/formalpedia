-- Prove2me | solution 1 for Nikodym.Params.Q_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:19:20.91317+00:00
-- url     : https://prove2.me/submissions/5d047475-d825-48b2-bf41-393270c3a4ad

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_5d.hex_6e.Thm_Nikodym_Params_Q_exp_inv
import Theorems.hex_2c.hex_d0.Thm_Nikodym_Params_floor_root_pow_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) (i : ℕ) : Q n q i ^ (n * 2 ^ i) ≤ q := by
  have := hq
  have hk : n * 2 ^ i ≠ 0 :=
    Nat.mul_ne_zero (ne_zero_of_one_le hn) (pow_ne_zero _ two_ne_zero)
  simpa [Q, Q_exp_inv] using floor_root_pow_le (q := q) hk
end Nikodym.Params
