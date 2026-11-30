-- Prove2me | solution 1 for N4Code.count_replace_argmin_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:57.43921+00:00
-- url     : https://prove2.me/submissions/12bdbc9c-de20-401e-abf9-acf714edb0a8

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_e4.hex_19.Thm_N4Code_argminType_is_type
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t (argminType C)) 1 = count C 1 - 1 :=
  count_replace_dec C t (argminType C) 1
    (by rw [ht]; decide)
    (by
      rcases argminType_is_type C with h3 | h5 | h6
      · rw [h3]; decide
      · rw [h5]; decide
      · rw [h6]; decide)
end N4Code
