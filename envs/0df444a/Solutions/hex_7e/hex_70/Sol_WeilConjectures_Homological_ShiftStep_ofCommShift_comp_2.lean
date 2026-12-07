-- Prove2me | solution 2 for WeilConjectures.Homological.ShiftStep.ofCommShift_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:09.43235+00:00
-- url     : https://prove2.me/submissions/d03866bb-ebd7-404e-9e1b-9db984b12fca

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
open CategoryTheory
variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]
theorem solution (Φ : 𝒞 ⥤ 𝒟) (Ψ : 𝒟 ⥤ ℰ) [Φ.CommShift ℤ] [Ψ.CommShift ℤ] :
    ofCommShift (Φ ⋙ Ψ) = (ofCommShift Φ).comp (ofCommShift Ψ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
