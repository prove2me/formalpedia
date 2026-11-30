-- Prove2me | solution 1 for N4Code.cast_linCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:21.235053+00:00
-- url     : https://prove2.me/submissions/5b0f4871-11f7-474a-956b-b692c8312fc1

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {m n a b c : ℕ} (h1 : m = n) (hsum1 : a + b + c = m) (hsum2 : a + b + c = n) :
    cast (congrArg Code h1) (linCode a b c hsum1) = linCode a b c hsum2 := by
  unfold linCode
  rw [cast_cast]
end N4Code
