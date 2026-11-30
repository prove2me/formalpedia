-- Prove2me | solution 1 for Nikodym.LowerBound.pow_mul_le_of_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:06:12.673443+00:00
-- url     : https://prove2.me/submissions/7a57950a-04f3-4654-9ada-ef32849e1b1d

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution {L X q m : ℕ} (hm : 0 < m) (h : q * L ≤ X) :
    L ^ m * q ≤ X ^ m :=
  calc L ^ m * q ≤ L ^ m * q ^ m := Nat.mul_le_mul_left _ (Nat.le_self_pow hm.ne' q)
    _ = (q * L) ^ m := by ring
    _ ≤ X ^ m := Nat.pow_le_pow_left h m
end Nikodym.LowerBound
