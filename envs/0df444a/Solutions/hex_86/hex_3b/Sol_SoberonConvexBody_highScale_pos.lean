-- Prove2me | solution 1 for SoberonConvexBody.highScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:45.582029+00:00
-- url     : https://prove2.me/submissions/678fa053-936d-4889-b125-51ea4ff85c2a

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_7e.hex_55.Thm_SoberonConvexBody_SphereGeometry_coordinateMoment_pos


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution (i : Fin 5) : 0 < highScale i := by
  fin_cases i
  · change 0 < (3 / 2 : Real) * SphereGeometry.coordinateMoment {1,2,3}
    exact mul_pos (by norm_num) (SphereGeometry.coordinateMoment_pos _)
  · change 0 < (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,2,3}
    exact mul_pos (by norm_num) (SphereGeometry.coordinateMoment_pos _)
  · change 0 < (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,1,3}
    exact mul_pos (by norm_num) (SphereGeometry.coordinateMoment_pos _)
  · change 0 < (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,1,2}
    exact mul_pos (by norm_num) (SphereGeometry.coordinateMoment_pos _)
  · change 0 < (6 : Real) * SphereGeometry.coordinateMoment {0,1,2,3}
    exact mul_pos (by norm_num) (SphereGeometry.coordinateMoment_pos _)
end SoberonConvexBody
