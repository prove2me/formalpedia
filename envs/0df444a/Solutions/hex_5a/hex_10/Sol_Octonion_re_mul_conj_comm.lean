-- Prove2me | solution 1 for Octonion.re_mul_conj_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:48:43.817132+00:00
-- url     : https://prove2.me/submissions/17c3b7fb-d4d1-4567-9bdc-9315308e19e9

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_25.hex_e6.Thm_CompositionAlgebras_Octonion_conj_mul
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_aa.hex_95.Thm_Octonion_conj_conj
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords


attribute [local simp] Octonion.re_conj

set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x y : Octonion) :
    re (mul x (conj y)) = re (mul y (conj x)) := by
  rw [← re_conj (mul x (conj y)), conj_mul, conj_conj]
end Octonion
