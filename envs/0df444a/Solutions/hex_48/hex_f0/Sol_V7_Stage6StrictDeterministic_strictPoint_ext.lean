-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictPoint_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:29.322055+00:00
-- url     : https://prove2.me/submissions/49109637-4b39-4a91-8389-1ebc76bf1a0a

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {x y : StrictPoint} (h : x 0 = y 0) : x = y := by
  funext i
  fin_cases i
  exact h
end V7.Stage6StrictDeterministic
