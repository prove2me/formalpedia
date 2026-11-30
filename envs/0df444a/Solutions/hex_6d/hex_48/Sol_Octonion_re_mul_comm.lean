-- Prove2me | solution 1 for Octonion.re_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:17:30.825746+00:00
-- url     : https://prove2.me/submissions/d58ff4bf-5927-4135-ba4a-b414b55c4b9a

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords



set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x y : Octonion) : re (mul x y) = re (mul y x) := by
  simp only [re, mul, Fin.isValue]; norm_num; ring
end Octonion
