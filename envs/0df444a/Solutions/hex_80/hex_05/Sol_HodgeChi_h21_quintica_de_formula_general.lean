-- Prove2me | solution 1 for HodgeChi.h21_quintica_de_formula_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:40.009629+00:00
-- url     : https://prove2.me/submissions/04d4b95f-f1c8-43f4-b9f1-41b5d73d20cf

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution :
    (4 - chi3 5) / 2 - (pg 4 3 : Int) = 101 := by
  unfold chi3 pg; decide
end HodgeChi
