-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.pointBlowup_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:15.641205+00:00
-- url     : https://prove2.me/submissions/aa940912-418c-492a-9799-42b92a783d40

import Theorems.hex_da.hex_24.Thm_OAI_MaximalSeshadri_Geometry_Surface_pointBlowup_exists_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective MaximalSeshadri.SectionOpens


theorem _root_.solution (S : Surface) (L : LineBundle S.scheme)
    (hL : L.IsAmple) (r : ℕ) (p : Configuration S r) :
    Nonempty (PointBlowup S r p) := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.Surface.pointBlowup_exists_s01 S L hL r p
  | apply _root_.OAI.MaximalSeshadri.Geometry.Surface.pointBlowup_exists_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

