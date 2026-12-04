-- Prove2me | solution 1 for GlobalTheory.CatH.Mor.pullC_cupC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:37:30.087886+00:00
-- url     : https://prove2.me/submissions/71fac119-e9e2-446c-8f84-f45adadec4e1

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Theorems.hex_af.hex_a2.Thm_P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c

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
open GlobalTheory.CatH.Mor
variable {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C'] {F' : C' ⥤ ModuleCat.{0} R'}
  {σ : R →+* R'}
namespace GlobalTheory.CatH.Mor
theorem _root_.solution (M : Mor F F' σ) {μ : Mult F} {μ' : Mult F'} (hM : M.IsMult μ μ') {m n k : ℕ}
    (h : m + n = k) (f : Cn F m) (g : Cn F n) :
    M.pullC k (cupC μ h f g) = cupC μ' h (M.pullC m f) (M.pullC n g) := by
  funext s
  refine (hM _ _ _).trans ?_
  exact congrArg₂ (fun x y => μ'.mul _ x y) (M.τ_ev _ _ _ _ _ f) (M.τ_ev _ _ _ _ _ g)
end GlobalTheory.CatH.Mor
