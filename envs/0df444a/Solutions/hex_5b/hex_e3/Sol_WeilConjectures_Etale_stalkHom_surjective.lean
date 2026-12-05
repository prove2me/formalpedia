-- Prove2me | solution 1 for WeilConjectures.Etale.stalkHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:32.53708+00:00
-- url     : https://prove2.me/submissions/8ff8ab96-9886-4529-8a29-356d6bda9093

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Theorems.hex_86.hex_a6.Thm_WeilConjectures_Etale_exists_glue_ofArrows
import Theorems.hex_33.hex_b3.Thm_WeilConjectures_Etale_exists_point_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stalkHom_surjective`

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

/-- Surjectivity of the stalk map of a finite pushforward -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Y) :
    Function.Surjective (stalkHom f s G) := by
  intro v
  have hv := fun t : FibPt f s ↦
    (Scheme.pointSmallEtale t.1).toPresheafFiber_jointly_surjective (v t)
  choose W y τ hτ using hv
  let V := topEtale X
  let k : ∀ t, W t ⟶ (smallEtaleBaseChange f).obj V := fun t ↦
    MorphismProperty.Over.homMk
      (pullback.lift ((W t).hom ≫ f) (W t).hom (Category.comp_id _) :
        (W t).left ⟶ pullback V.hom f)
      (pullback.lift_snd _ _ _) trivial
  have hw : ∀ t, (y t).left ≫ (k t).left = fibLift f s s (Category.comp_id s) t := by
    intro t
    have hyt : (y t).left ≫ (W t).hom = t.1 := Over.w (y t)
    apply pullback.hom_ext
    · change (y t).left ≫ pullback.lift ((W t).hom ≫ f) (W t).hom _ ≫ pullback.fst _ _ = _
      erw [pullback.lift_fst, fibLift_fst]
      rw [← Category.assoc, hyt, t.2]
    · change (y t).left ≫ pullback.lift ((W t).hom ≫ f) (W t).hom _ ≫ pullback.snd _ _ = _
      erw [pullback.lift_snd, fibLift_snd]
      exact hyt
  obtain ⟨-, V', g, l', hl', P, ι, m, p, -, hcomm, hopen, hcov, hdisj, hp, hpm⟩ :=
    exists_point_cover f s V s (Category.comp_id s) W k (fun t ↦ (y t).left) hw
  obtain ⟨σ, hσ⟩ := exists_glue_ofArrows G ι hcov hdisj (fun t ↦ inferInstance)
    (fun t ↦ G.obj.map (m t).op (τ t))
  let x' : (Scheme.pointSmallEtale s).fiber.obj V' := Over.homMk l' hl'
  refine ⟨(Scheme.pointSmallEtale s).toPresheafFiber V' x'
    ((smallEtalePushforward f).obj G).obj σ, ?_⟩
  funext t
  change stalkMap f s G t _ = v t
  erw [toPresheafFiber_stalkMap_apply]
  have hpt : p t ≫ (P t).hom = t.1 := by
    have h1 : (P t).hom = (ι t).left ≫ ((smallEtaleBaseChange f).obj V').hom :=
      (MorphismProperty.Over.w (ι t)).symm
    rw [h1, ← Category.assoc, hp t]
    exact fibLift_snd f s _ _ t
  let p' : (Scheme.pointSmallEtale t.1).fiber.obj (P t) := Over.homMk (p t) hpt
  have hp' : (Scheme.pointSmallEtale t.1).fiber.map (ι t) p' = liftPt f s t x' := by
    apply Over.OverMorphism.ext
    exact hp t
  have hm' : (Scheme.pointSmallEtale t.1).fiber.map (m t) p' = y t := by
    apply Over.OverMorphism.ext
    exact hpm t
  rw [← hp']
  have e1 := (Scheme.pointSmallEtale t.1).toPresheafFiber_w_apply (ι t) p' G.obj σ
  have e2 := (Scheme.pointSmallEtale t.1).toPresheafFiber_w_apply (m t) p' G.obj (τ t)
  rw [hσ t] at e1
  rw [hm'] at e2
  exact e1.symm.trans (e2.trans (hτ t))

end WeilConjectures.Etale
end

end
