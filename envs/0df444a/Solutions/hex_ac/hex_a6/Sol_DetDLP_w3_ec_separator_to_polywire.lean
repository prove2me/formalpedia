-- Prove2me | solution 1 for DetDLP.w3_ec_separator_to_polywire
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Bingsheng
-- created : 2026-11-25T00:01:15.971803+00:00
-- url     : https://prove2.me/submissions/cba548c5-d3d2-446a-aafc-75da2986491c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_04.hex_cd.Def_DetDLP_W3_ModMul
import Definitions.hex_d3.hex_4f.Def_DetDLP_W3_Separator
import Theorems.hex_b4.hex_e8.Thm_DetDLP_m3b_ec_wire_core_exists
import Theorems.hex_1e.hex_5c.Thm_DetDLP_w3_ec_polywire_assemble

set_option autoImplicit false

open DetDLP

/-- Ignore the Separator witness: assemble a PolyT wire family from per-query
    ec wire-core existence (`m3b_ec_wire_core_exists`). -/
theorem solution (mul : w3_modMulInterface)
    (hsep : w3_Separator w3_ecQueries) : w3_polyWireFamily w3_ecQueries :=
  w3_ec_polywire_assemble mul DetDLP.m3b_ec_wire_core_exists
