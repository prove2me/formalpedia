-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_isIso_psi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:20.845377+00:00
-- url     : https://prove2.me/submissions/09a18c59-4627-4051-9470-08e0ac86abd8

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_isIso_psi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open ProLim CohPb

open WeilConjectures WeilConjectures.Etale in

/-- A base change criterion through strict henselizations -/
theorem _root_.solution
    {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f']
    (hψ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'), IsIso (WeilConjectures.Etale.ShStalk.psi g s'))
    (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    IsIso (higherDirectImageBaseChange h q G) := by
  have hstalk : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'),
      Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
        (higherDirectImageBaseChange h q G)) := by
    intro Ω _ _ s'
    have := hψ Ω s'
    have := isIso_phiY h s'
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
        ((bijective_PhiBC h s' q G).comp (stalkEquiv (s' ≫ g) f q G).bijective)
    exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G) y) hχ).1 hb
  have hP := isConservative_pointSmallEtale_ulift (fun t : X' ↦ algPt X' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X' t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X' ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map (higherDirectImageBaseChange h q G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t))).sheafFiber.map
      (higherDirectImageBaseChange h q G))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact hstalk _ (algPt X' t)
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _
end

end
