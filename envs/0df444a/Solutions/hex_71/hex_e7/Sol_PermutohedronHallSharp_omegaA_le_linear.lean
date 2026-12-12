-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_le_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:28:19.997517+00:00
-- url     : https://prove2.me/submissions/6a1a1dcb-ed06-4c2f-89c5-773646bbc30a

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (s : Nat) (hs : s ≥ 1) :
    omegaA s ≤ 150 * (Int.ofNat s - 1) := by
  match s with
  | 0 => omega
  | 1 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 2 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 3 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 4 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 5 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | _ + 6 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
