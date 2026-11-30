-- Prove2me | solution 1 for Octonion.tbl_4_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:36:12.360398+00:00
-- url     : https://prove2.me/submissions/a65bf485-0f8f-42ac-8972-37f08a3c2d8b

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_dc.hex_6a.Def_CompositionAlgebras_OctonionNucleus
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords



set_option autoImplicit true
set_option maxHeartbeats 4000000
open Octonion
namespace Octonion
theorem _root_.solution : mul (basisVec 4) (basisVec 5) = basisVec 7 := by
  ext m; fin_cases m <;> simp [mul, basisVec]
end Octonion
