-- Prove2me | solution 1 for WeilConjectures.Etale.exists_germ_rep_higherDirectImage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:36.294019+00:00
-- url     : https://prove2.me/submissions/79ef72ac-3a82-4656-b4e8-7b7c8bb08fee

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_germ_rep_higherDirectImage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

private instance instSolutionAux1 : PreservesFilteredColimitsOfSize.{0, 0} (forget Ab.{1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 0} _

open WeilConjectures WeilConjectures.Etale in

/-- Germs of higher direct images come from affine étale neighbourhoods -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj G))) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (v : (Scheme.pointSmallEtale s).fiber.obj V)
      (x : ToType ((relHPre f q G).obj (op V))),
      (Scheme.pointSmallEtale s).toPresheafFiber V v ((higherDirectImage f q).obj G).obj
        ((toHigherDirectImage f q G).app (op V) x) = z := by
  let Φ := Scheme.pointSmallEtale s
  let P := relHPre f q G
  let t := toHigherDirectImage f q G

  have hiso : IsIso (Φ.presheafFiber.map t) :=
    inferInstanceAs (IsIso (Φ.presheafFiber.map (CategoryTheory.toSheafify _ P)))
  let w := (inv (Φ.presheafFiber.map t)) z
  have hw : (Φ.presheafFiber.map t) w = z := by
    change (inv (Φ.presheafFiber.map t) ≫ Φ.presheafFiber.map t) z = z
    rw [IsIso.inv_hom_id]; rfl
  obtain ⟨V₀, v₀, x₀, hx₀⟩ := Φ.toPresheafFiber_jointly_surjective w
  have hz : Φ.toPresheafFiber V₀ v₀ ((higherDirectImage f q).obj G).obj (t.app (op V₀) x₀) = z := by
    rw [← hw, ← hx₀]
    exact (ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality t V₀ v₀) x₀).symm

  obtain ⟨_, ⟨O, hO, rfl⟩, hpO, -⟩ :=
    V₀.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (v₀.left (default : Spec (.of Ω)))) isOpen_univ
  let O' : V₀.left.Opens := O
  have hrange : Set.range v₀.left ⊆ (O' : Set V₀.left) := by
    rintro _ ⟨a, rfl⟩
    change Spec (.of Ω) at a
    have ha : a = default := Subsingleton.elim _ _
    subst ha
    exact hpO
  let l : Spec (.of Ω) ⟶ O'.toScheme := IsOpenImmersion.lift O'.ι v₀.left (by
    rw [Scheme.Opens.range_ι]
    exact hrange)
  have hl : l ≫ O'.ι = v₀.left := IsOpenImmersion.lift_fac _ _ _
  let v' : Φ.fiber.obj (LocConstU.openObj O') :=
    Over.homMk l (by
      change l ≫ O'.ι ≫ V₀.hom = s
      rw [← Category.assoc, hl]
      exact Over.w v₀)
  have hv' : Φ.fiber.map (LocConstU.openHom O') v' = v₀ := by
    apply Over.OverMorphism.ext
    exact hl
  have : IsAffine O'.toScheme := hO
  refine ⟨LocConstU.openObj O', this, v', P.map (LocConstU.openHom O').op x₀, ?_⟩
  rw [← hz]
  have e1 : t.app (op (LocConstU.openObj O')) (P.map (LocConstU.openHom O').op x₀) =
      ((higherDirectImage f q).obj G).obj.map (LocConstU.openHom O').op (t.app (op V₀) x₀) := by
    have := ConcreteCategory.congr_hom (t.naturality (LocConstU.openHom O').op) x₀
    simpa only [ConcreteCategory.comp_apply] using this
  rw [e1, GrothendieckTopology.Point.toPresheafFiber_w_apply, hv']
end

end
