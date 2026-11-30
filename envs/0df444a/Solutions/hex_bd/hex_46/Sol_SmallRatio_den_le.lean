-- Prove2me | solution 1 for SmallRatio.den_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T21:34:23.523897+00:00
-- url     : https://prove2.me/submissions/c3ab823b-3a37-4676-a6a2-ba13f5977d8c

module
public import Definitions.hex_7b.hex_65.Def_SmallRatio_Defs
public import Definitions.hex_ce.hex_e4.Def_SmallRatio_Euclid
public import Theorems.hex_e1.hex_91.Thm_SmallRatio_pos_rem_of_le_steps
public import Theorems.hex_3e.hex_f0.Thm_SmallRatio_rem_den_identity

set_option autoImplicit true
@[expose] public section
public section
open SmallRatio
open Finset
variable {k h : ℕ}
variable (hh : 0 < h) (hhk : h < k) (hc : Nat.Coprime k h)
include hh hhk hc
namespace SmallRatio
theorem _root_.solution {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ steps k h) : den k h j ≤ k := by
  have e := rem_den_identity hh hhk hc (show j - 1 ≤ steps k h by omega)
  rw [show j - 1 + 1 = j by omega] at e
  have hp := pos_rem_of_le_steps hh hhk hc (show j - 1 ≤ steps k h by omega)
  nlinarith
end SmallRatio
