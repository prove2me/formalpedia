-- Prove2me | solution 1 for Nikodym.two_rpow_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:31:32.417936+00:00
-- url     : https://prove2.me/submissions/13e2d1d2-9dd2-4d64-9634-b1cd903dd710

import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution (k : ℕ) : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [show (1 : ℝ) - ((k + 1 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring, rpow_neg zero_le_two,
    rpow_natCast, inv_pow]
end Nikodym
