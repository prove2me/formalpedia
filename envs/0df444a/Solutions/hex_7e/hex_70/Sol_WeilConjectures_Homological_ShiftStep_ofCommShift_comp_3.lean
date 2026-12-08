-- Prove2me | solution 3 for WeilConjectures.Homological.ShiftStep.ofCommShift_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:31.391946+00:00
-- url     : https://prove2.me/submissions/fe59de89-5db7-43ef-aeb2-fe590b514792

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofCommShift; try unfold comp; first | rfl | omega | ring | norm_num | simp_all | grind)
