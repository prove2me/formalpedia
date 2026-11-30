-- Prove2me | solution 1 for P2M_O3_pairing_neg_right__d98ee631228f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:28:53.72226+00:00
-- url     : https://prove2.me/submissions/7ed49963-aa00-4549-970f-c1fa471cc39b

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (x y : Vec d) :
    pairing x (-y) = -pairing x y := by
  exact pairing_neg_right x y
end O3
