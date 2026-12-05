-- Prove2me | solution 1 for WeilConjectures.Etale.stalkHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:31.266182+00:00
-- url     : https://prove2.me/submissions/980816f8-ce41-4e2b-b1ad-147c6d7530af

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Theorems.hex_33.hex_b3.Thm_WeilConjectures_Etale_exists_point_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stalkHom_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

variable {f s}

variable [IsFinite f] [IsAlgClosed Ω]

set_option maxHeartbeats 1600000 in

/-- Injectivity of the stalk map of a finite pushforward -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Y) :
    Function.Injective (stalkHom f s G) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, x, σ, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective z
  have hzt : ∀ t : FibPt f s, (Scheme.pointSmallEtale t.1).toPresheafFiber
      ((smallEtaleBaseChange f).obj V) (liftPt f s t x) G.obj σ =
      (Scheme.pointSmallEtale t.1).toPresheafFiber
      ((smallEtaleBaseChange f).obj V) (liftPt f s t x) G.obj 0 := by
    intro t
    have h1 := congrFun hz t
    change stalkMap f s G t ((Scheme.pointSmallEtale s).toPresheafFiber V x
      ((smallEtalePushforward f).obj G).obj σ) = 0 at h1
    erw [toPresheafFiber_stalkMap_apply] at h1
    exact h1.trans (map_zero _).symm
  have hloc := fun t ↦ ((Scheme.pointSmallEtale t.1).toPresheafFiber_eq_iff' _ _ _ _).1 (hzt t)
  choose W k y hy hσ using hloc
  obtain ⟨-, V', g, l', hl', P, ι, m, p, hgl, hcomm, hopen, hcov, -, -, -⟩ :=
    exists_point_cover f s V x.left (Over.w x) W k (fun t ↦ (y t).left)
      (fun t ↦ congrArg (fun a ↦ a.left) (hy t))
  let x' : (Scheme.pointSmallEtale s).fiber.obj V' := Over.homMk l' hl'
  have hx' : (Scheme.pointSmallEtale s).fiber.map g x' = x := by
    apply Over.OverMorphism.ext
    exact hgl
  have hσ' : G.obj.map ((smallEtaleBaseChange f).map g).op σ = 0 := by
    refine isSeparated_ofArrows G ι hcov (fun t ↦ ?_)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomm t, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, hσ t, map_zero, map_zero, map_zero]
  rw [← hx', ← GrothendieckTopology.Point.toPresheafFiber_w_apply]
  change (Scheme.pointSmallEtale s).toPresheafFiber V' x' ((smallEtalePushforward f).obj G).obj
    (G.obj.map ((smallEtaleBaseChange f).map g).op σ) = 0
  rw [hσ']
  exact map_zero _

end WeilConjectures.Etale
end

end
