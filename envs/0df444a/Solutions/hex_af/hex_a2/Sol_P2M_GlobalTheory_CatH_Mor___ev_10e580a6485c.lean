-- Prove2me | solution 1 for P2M_GlobalTheory_CatH_Mor___ev_10e580a6485c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:39:49.693168+00:00
-- url     : https://prove2.me/submissions/bd861697-6e00-4081-8db8-2abe3e142128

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
open GlobalTheory.CatH.Mor
variable {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C'] {F' : C' ⥤ ModuleCat.{0} R'}
  {σ : R →+* R'}
namespace GlobalTheory.CatH.Mor
theorem _root_.solution (M : Mor F F' σ) {n k : ℕ} (s : ComposableArrows C' k) (p : Fin (n + 1) → Fin (k + 1))
    (hp : Monotone p) (j : Fin (k + 1)) (h : p (Fin.last n) ≤ j) (x : Cn F n) :
    M.τ _ (ev (s ⋙ M.G) p hp j h x) = ev s p hp j h (M.pullC n x) :=
  M.nat _ _
end GlobalTheory.CatH.Mor
