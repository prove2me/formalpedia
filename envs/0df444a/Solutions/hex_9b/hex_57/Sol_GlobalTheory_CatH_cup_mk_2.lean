-- Prove2me | solution 2 for GlobalTheory.CatH.cup_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:02:20.044461+00:00
-- url     : https://prove2.me/submissions/f812c193-ab99-45f8-8fc1-a1e7b6e76acd

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.CatH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {F : C ⥤ ModuleCat.{0} R}
variable (μ : Mult F)
theorem solution {m n k : ℕ} (h : m + n = k) (f : LinearMap.ker (d F m)) (g : LinearMap.ker (d F n)) :
    cup μ h (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = Submodule.Quotient.mk (cupZ μ h f g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
