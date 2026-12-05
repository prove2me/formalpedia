-- Prove2me | solution 1 for WeilConjectures.Etale.stalkHom_bcMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:45.326054+00:00
-- url     : https://prove2.me/submissions/4383a37f-e402-4c31-9693-1e6351cb3e96

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stalkHom_bcMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

section Stalk

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ X')

set_option maxHeartbeats 800000 in

/-- Stalks of the finite base change map, point by point -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale (s' ≫ g)).sheafFiber.obj ((smallEtalePushforward f).obj G)))
    (t' : FibPt f' s') :
    stalkHom f' s' ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)
          ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G) z)) t' =
      (sheafFiberPullbackIso g' t'.1).hom.app G
        (stalkHom f (s' ≫ g) G z (fibPtEquiv h s' t')) := by
  obtain ⟨V, x, σ, rfl⟩ := (Scheme.pointSmallEtale (s' ≫ g)).toPresheafFiber_jointly_surjective z
  have U1 := ConcreteCategory.congr_hom
    (toPresheafFiber_sheafFiberPullbackIso_hom g s' ((smallEtalePushforward f).obj G) V x) σ
  have U2 := ConcreteCategory.congr_hom
    (toPresheafFiber_sheafFiberPullbackIso_hom g' t'.1 G ((smallEtaleBaseChange f).obj V)
      (liftPt f (s' ≫ g) (fibPtEquiv h s' t') x)) σ
  simp only [ConcreteCategory.comp_apply] at U1 U2
  change stalkMap f' s' _ t' ((Scheme.pointSmallEtale s').presheafFiber.map ((bcMap h).app G).hom
      ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G)
        ((Scheme.pointSmallEtale (s' ≫ g)).toPresheafFiber V x
          ((smallEtalePushforward f).obj G).obj σ))) =
    (sheafFiberPullbackIso g' t'.1).hom.app G (stalkMap f (s' ≫ g) G (fibPtEquiv h s' t')
      ((Scheme.pointSmallEtale (s' ≫ g)).toPresheafFiber V x
        ((smallEtalePushforward f).obj G).obj σ))
  erw [U1, GrothendieckTopology.Point.toPresheafFiber_naturality_apply,
    toPresheafFiber_stalkMap_apply, toPresheafFiber_stalkMap_apply, U2, bc_point,
    ← bcMap_transpose_apply, GrothendieckTopology.Point.toPresheafFiber_w_apply]
  rfl

variable [IsFinite f]

end Stalk

end WeilConjectures.Etale
end

end
