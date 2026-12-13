-- Prove2me | solution 1 for Heilbronn.Giraudin.giraudin_bound
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T20:22:04.690716+00:00
-- url     : https://prove2.me/submissions/b2b24efc-b497-4f67-8152-7801bbe80831

import Definitions.hex_ef.hex_f3.Def_HeilGiraudinConfiguration
import Definitions.hex_e6.hex_0e.Def_HeilGiraudinCardinality
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation
import Theorems.hex_be.hex_6f.Thm_Heilbronn_Giraudin_giraudin_bound_of_lt
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem solution : BigOSpeedrun.HeilbronnTriangle.Bound ((4 : ℚ) / 619519) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)
