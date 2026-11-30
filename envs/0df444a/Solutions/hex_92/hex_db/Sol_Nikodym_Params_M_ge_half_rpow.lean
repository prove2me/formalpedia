-- Prove2me | solution 1 for Nikodym.Params.M_ge_half_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:11:37.731181+00:00
-- url     : https://prove2.me/submissions/6c8178b9-bc26-4ef0-b389-22fdbc6391de

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f7.hex_36.Thm_Nikodym_Params_half_le_floor
import Theorems.hex_25.hex_53.Thm_Nikodym_Params_two_le_rpow_M

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (q : ℝ) ^ (1 / (n : ℝ)) / 2 ≤ (M n q : ℝ) :=
  half_le_floor (two_le_rpow_M hn hh hq)
end Nikodym.Params
