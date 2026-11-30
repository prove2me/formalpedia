-- Prove2me | solution 1 for Nikodym.Params.D_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:57:57.487163+00:00
-- url     : https://prove2.me/submissions/ab517260-1407-4738-a71c-697984a64b11

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_71.hex_89.Thm_Nikodym_Params_Q_pos

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hq : 1 ≤ q) {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) : D n q j ≤ D n q i := by
  have hunion := prod_Ico_consecutive (Q n q) hj hji
  rw [D, D, ← hunion]
  exact Nat.le_mul_of_pos_right _ (one_le_prod' fun k _ ↦ Q_pos hq k)
end Nikodym.Params
