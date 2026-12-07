-- Prove2me | solution 2 for QseriesFormalization.Ch10.eps_maps_shB0_to_shB1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:42.176591+00:00
-- url     : https://prove2.me/submissions/ec966b4a-9161-4c97-913c-92f15e9c00e9

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : PhiInt.eps * shB0 = shB1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
