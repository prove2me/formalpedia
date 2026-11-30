-- Prove2me | solution 1 for SZ.coupling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:31:53.304847+00:00
-- url     : https://prove2.me/submissions/1f956fa3-277a-4af5-81bd-14b1caafd384

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Theorems.hex_ed.hex_e3.Thm_SZ_witY_eq
import Theorems.hex_df.hex_6c.Thm_SZ_digitReal_translate


set_option autoImplicit false
open SZ
namespace SZ
theorem _root_.solution : 4 + witX = Real.sqrt 3 * (2 + witY) := by
  have h := digitReal_translate
  rw [witY_eq, witX]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [h, hs]
end SZ
