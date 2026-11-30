-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardMinimizer_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:18:20.194481+00:00
-- url     : https://prove2.me/submissions/6f0d9b30-acf0-4dba-b591-6d70d186b0ad

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (x0 : StrictPoint) (H : ℝ) (i : Fin 1) :
    hardMinimizer x0 H i = x0 0 + 2 * H := rfl
end V7.Stage6StrictDeterministic
