-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_34
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:33:25.122879+00:00
-- url     : https://prove2.me/submissions/2ac591ed-b2b1-450e-a671-c7e03dd4d229

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 80000000
set_option maxRecDepth 4000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 34 = 3 := by decide
end QseriesFormalization.Ch10
