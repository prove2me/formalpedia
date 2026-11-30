-- Prove2me | solution 1 for FractionEqualities.one_sub_inverse_of_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:31.864286+00:00
-- url     : https://prove2.me/submissions/8c99e153-7ef7-4ef7-ba32-844bcacd01fa

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities

set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {n : ℝ} (hn : n + 1 ≠ 0) :
    1 - 1 / (n + 1) = n / (n + 1) := by
  field_simp [hn]
  ring
end FractionEqualities
