-- Prove2me | solution 1 for O3.Stage3Anchor.p_mul_conjugateExponent_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:57:55.45583+00:00
-- url     : https://prove2.me/submissions/72921167-48fc-4153-a4ab-e7c4097bc700

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Theorems.hex_b6.hex_05.Thm_O3_Stage2RouteB_mul_conjugateExponent_sub_one


set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {p : ℝ} (hp : 1 < p) :
    p * (conjugateExponent p - 1) = conjugateExponent p := by
  have h := Stage2RouteB.mul_conjugateExponent_sub_one hp
  nlinarith
end O3.Stage3Anchor
