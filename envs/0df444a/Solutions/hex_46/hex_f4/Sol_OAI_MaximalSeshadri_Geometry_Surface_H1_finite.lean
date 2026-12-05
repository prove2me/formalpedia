-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.H1_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:12.08171+00:00
-- url     : https://prove2.me/submissions/002d9ba4-2fa0-479a-8af5-fa62600c1da9

import Theorems.hex_46.hex_86.Thm_OAI_MaximalSeshadri_Geometry_Surface_H1_finite_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective


theorem _root_.solution (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) :
    letI := Module.compHom (cohomology L.sheaf 1) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf 1) := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.Surface.H1_finite_s01 S A hA L
  | apply _root_.OAI.MaximalSeshadri.Geometry.Surface.H1_finite_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

