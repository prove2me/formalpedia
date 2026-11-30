-- Prove2me | solution 1 for ColomboGeneralK2.antiDiagonalPairEquiv_right_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:12.292322+00:00
-- url     : https://prove2.me/submissions/6f74f0c1-a402-42c2-9378-3dcf4480908b

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_c7.hex_e1.Thm_ColomboGeneralK2_antiPowerPerm_pair_values

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {s : Nat} (q : Fin s) :
    ((antiDiagonalPairEquiv s (q, 1) : Fin (2 * s)) : Nat) =
      2 * s - 1 - q :=
  (antiPowerPerm_pair_values s).2 q
end ColomboGeneralK2
