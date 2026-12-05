-- Prove2me | solution 2 for OAI.MaximalSeshadri.Geometry.IntegralCurve.ample_degree_positive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:41.343632+00:00
-- url     : https://prove2.me/submissions/21beed48-29ef-4e45-bd3b-c748fdc64597

import Theorems.hex_c5.hex_b0.Thm_OAI_MaximalSeshadri_Geometry_IntegralCurve_ample_degree_positive_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective


theorem _root_.solution (S : Surface) (C : IntegralCurve S)
    (L : LineBundle S.scheme) (hL : L.IsAmple) : 0 < curveDegree S L C := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.IntegralCurve.ample_degree_positive_s01 S C L hL
  | apply _root_.OAI.MaximalSeshadri.Geometry.IntegralCurve.ample_degree_positive_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

