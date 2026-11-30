-- Prove2me | solution 1 for FractionEqualities.frac_special
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:11:27.484784+00:00
-- url     : https://prove2.me/submissions/58b26513-9f88-4b6c-b68e-9374a349c404

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Theorems.hex_d8.hex_ce.Thm_P2M_FractionEqualities_frac_cancel__32b40195060e
import Theorems.hex_2a.hex_5e.Thm_FractionEqualities_one_sub_frac
import Theorems.hex_cd.hex_0a.Thm_div_add_div_same


set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {a b c : ℝ} (hbc : b ≠ c) (hc : c + 1 ≠ 0) :
    (a + (b + 1)) / (c + 1) = (1 - (b + 1) / (c + 1)) * (a / (c - b)) + (b + 1) / (c + 1) := by
  rw [one_sub_frac hc, frac_cancel']
  · exact (div_add_div_same _ _ _).symm
  · exact sub_ne_zero_of_ne hbc.symm
end FractionEqualities
