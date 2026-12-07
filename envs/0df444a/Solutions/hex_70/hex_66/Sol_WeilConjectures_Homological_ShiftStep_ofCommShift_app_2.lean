-- Prove2me | solution 2 for WeilConjectures.Homological.ShiftStep.ofCommShift_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:42.719671+00:00
-- url     : https://prove2.me/submissions/d18e41e7-c774-48a3-882d-54eeb75da429

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
open CategoryTheory
variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]
theorem solution (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] (K : 𝒞) :
    (ofCommShift Φ).app K = (Φ.commShiftIso (1 : ℤ)).hom.app K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
