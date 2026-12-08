-- Prove2me | solution 3 for WeilConjectures.Homological.ShiftStep.ofCommShift_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:22.013956+00:00
-- url     : https://prove2.me/submissions/7ac290fa-5f05-42ea-8294-b5e126df548e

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
  | (try unfold hom.app; first | rfl | omega | ring | norm_num | simp_all | grind)
