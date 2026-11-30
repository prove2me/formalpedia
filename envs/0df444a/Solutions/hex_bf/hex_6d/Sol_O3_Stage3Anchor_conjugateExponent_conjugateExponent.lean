-- Prove2me | solution 1 for O3.Stage3Anchor.conjugateExponent_conjugateExponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:00.650472+00:00
-- url     : https://prove2.me/submissions/47668fc7-424b-4fc0-b9e4-feb3f11b8254

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Theorems.hex_a7.hex_90.Thm_O3_conjugateExponent_eq


set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {p : ℝ} (hp : 1 < p) :
    conjugateExponent (conjugateExponent p) = p := by
  rw [conjugateExponent_eq, conjugateExponent_eq]
  have hpm : p - 1 ≠ 0 := by linarith
  field_simp [hpm]
  ring
end O3.Stage3Anchor
