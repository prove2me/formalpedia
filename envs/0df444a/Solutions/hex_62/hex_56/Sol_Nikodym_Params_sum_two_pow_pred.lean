-- Prove2me | solution 1 for Nikodym.Params.sum_two_pow_pred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:17:48.703161+00:00
-- url     : https://prove2.me/submissions/107080ef-d2a2-44b2-88a7-cc97cb7a3234

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - 1 - j) = 2 ^ (i - 1) - 1 := by
  have h : i ≤ (i - 1) + 1 := by omega
  rw [sum_Ico_reflect (fun k ↦ 2 ^ k) 1 h]
  have h0 : i - 1 + 1 - i = 0 := by omega
  have h1 : i - 1 + 1 - 1 = i - 1 := by omega
  rw [h0, h1, Nat.Ico_zero_eq_range, Nat.geomSum_eq (le_rfl : 2 ≤ 2), Nat.div_one]
end Nikodym.Params
