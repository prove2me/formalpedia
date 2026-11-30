-- Prove2me | solution 1 for Nikodym.card_ge_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:34:32.838336+00:00
-- url     : https://prove2.me/submissions/66e86a7a-fe91-48a3-b65a-69e46147db2c

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
import Theorems.hex_14.hex_db.Thm_Nikodym_LowerBound_algebraInterface
import Theorems.hex_d8.hex_71.Thm_Nikodym_LowerBound_card_ge_pow_sub_of_interface


set_option autoImplicit true
open Real
open Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
namespace Nikodym
theorem _root_.solution (hd : 2 ≤ d) (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F : ℝ) ^ d -
        (8 * d ^ 2 + 1) * (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ))) ≤
      N.card :=
  LowerBound.card_ge_pow_sub_of_interface (LowerBound.algebraInterface F d) hd N hN
end Nikodym
