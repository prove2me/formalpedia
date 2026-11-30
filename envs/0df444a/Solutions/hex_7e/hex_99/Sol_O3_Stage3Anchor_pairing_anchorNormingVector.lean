-- Prove2me | solution 1 for O3.Stage3Anchor.pairing_anchorNormingVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:59.899256+00:00
-- url     : https://prove2.me/submissions/858c6fd4-aa4a-43de-ae6e-830948855b3b

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Theorems.hex_f5.hex_91.Thm_O3_Stage3Anchor_anchorNormingVector_eq_inv_smul_dualityMap
import Theorems.hex_fc.hex_70.Thm_O3_Stage2RouteB_pairing_dualityMap_self
import Theorems.hex_8f.hex_51.Thm_O3_Stage2RouteD_pairing_dualityMap_self
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm


set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {p : ℝ} (hp : 1 < p) {d : ℕ}
    (g : Vec d) (hg : g ≠ 0) :
    pairing g (anchorNormingVector (conjugateExponent p) g) =
      lpNorm (conjugateExponent p) g := by
  let q := conjugateExponent p
  change pairing g (anchorNormingVector q g) = lpNorm q g
  have hq : 1 < q := one_lt_conjugateExponent hp
  have hn : 0 < lpNorm q g := lpNorm_pos_of_ne_zero hg
  rw [anchorNormingVector_eq_inv_smul_dualityMap hq g hg]
  rw [Stage2RouteD.pairing_smul_right, pairing_comm]
  rw [Stage2RouteB.pairing_dualityMap_self hq]
  field_simp [hn.ne']
end O3.Stage3Anchor
