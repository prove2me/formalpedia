-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_mono_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:29:26.990782+00:00
-- url     : https://prove2.me/submissions/c1c684ef-fb8d-4837-9a4c-599218237fd6

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (s : Nat) (hs : s ≥ 1) :
    omegaA s ≤ omegaA (s + 1) := by
  match s with
  | 0 => omega
  | 1 => simp only [omegaA]; omega
  | 2 => simp only [omegaA]; omega
  | 3 => simp only [omegaA]; omega
  | 4 => simp only [omegaA]; omega
  | 5 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | _ + 6 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
