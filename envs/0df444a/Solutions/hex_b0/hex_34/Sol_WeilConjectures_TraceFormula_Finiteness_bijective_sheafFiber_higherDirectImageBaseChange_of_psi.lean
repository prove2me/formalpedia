-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.bijective_sheafFiber_higherDirectImageBaseChange_of_psi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:11:13.069162+00:00
-- url     : https://prove2.me/submissions/84bf756b-b41f-407b-bd01-4c3f107f03c9

import Mathlib
import Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.bijective_sheafFiber_higherDirectImageBaseChange_of_psi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {X X' : Scheme.{0}}
  (g : X' ⟶ X)
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

/-- Base change is bijective on stalks under universal homeomorphism -/
theorem _root_.solution
    (hH : PsiUnivHomeoHyp g) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)) := by
  obtain ⟨h1, h2, h3⟩ := hH Ω s'
  have hP := isPullback_phiY h s'
  have : IsIntegralHom (phiY h s') := MorphismProperty.of_isPullback (P := @IsIntegralHom) hP.flip h1
  have : UniversallyInjective (phiY h s') :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hP.flip h2
  have : Surjective (phiY h s') := MorphismProperty.of_isPullback (P := @Surjective) hP.flip h3
  have hχ : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
      ((higherDirectImage f q).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) =
      (stalkEquiv s' f' q ((smallEtalePullback g').obj G)).symm ∘ PhiBC h s' q G ∘
        stalkEquiv (s' ≫ g) f q G := by
    funext z
    apply (stalkEquiv s' f' q ((smallEtalePullback g').obj G)).injective
    rw [stalk_baseChange h s' q G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) := by
    rw [hc]
    exact (stalkEquiv s' f' q _).symm.bijective.comp
      ((bijective_PhiBC_univHomeo h s' q G).comp (stalkEquiv (s' ≫ g) f q G).bijective)
  exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
    (higherDirectImageBaseChange h q G) y) hχ).1 hb

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
