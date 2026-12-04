-- Prove2me | solution 1 for GlobalTheory.CatH.Mor.pull_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:04:50.995257+00:00
-- url     : https://prove2.me/submissions/4cdff4e1-0e9a-4f10-81b6-e35de86cb3f5

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Theorems.hex_5c.hex_8d.Thm_GlobalTheory_CatH_Mor_pullC_cupC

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
    (h : m + n = k) (x : H F m) (y : H F n) :
    M.pull k (cup μ h x y) = cup μ' h (M.pull m x) (M.pull n y) := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (M.pullC_cupC hM h f g))
end GlobalTheory.CatH.Mor
