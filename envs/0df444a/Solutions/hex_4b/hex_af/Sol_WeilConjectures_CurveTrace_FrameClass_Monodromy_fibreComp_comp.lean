-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FrameClass.Monodromy.fibreComp_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:12:54.829618+00:00
-- url     : https://prove2.me/submissions/332e5be8-4ee5-4096-b7c8-86229dcb7407

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.FrameClass.Monodromy.fibreComp_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.Monodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

variable {X Y Z : Scheme.{0}}
  (f : Y ⟶ X)
  (g : Z ⟶ Y)
  (s : Spec (.of Ω) ⟶ Z)

/-- Points of étale neighbourhoods under a composite -/
theorem _root_.solution (V : X.Etale)
    (x : (Scheme.pointSmallEtale ((s ≫ g) ≫ f)).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.map ((CohPb.bcComp g f).hom.app V)
      (fiberCompEquiv (g ≫ f) s V
        (Over.homMk x.left ((Over.w x).trans (Category.assoc s g f)))) =
    fiberCompEquiv g s ((smallEtaleBaseChange f).obj V) (fiberCompEquiv f (s ≫ g) V x) := by
  let x' : (Scheme.pointSmallEtale (s ≫ g ≫ f)).fiber.obj V :=
    Over.homMk x.left ((Over.w x).trans (Category.assoc s g f))
  let u := fiberCompEquiv (g ≫ f) s V x'
  let a := fiberCompEquiv f (s ≫ g) V x
  let v := fiberCompEquiv g s ((smallEtaleBaseChange f).obj V) a
  let b := (CohPb.bcComp g f).hom.app V
  have hb : b.left ≫ pullback.snd (pullback.snd V.hom f) g = pullback.snd V.hom (g ≫ f) :=
    MorphismProperty.Over.w b
  have hu₁ : u.left ≫ pullback.fst V.hom (g ≫ f) = x.left := pullback.lift_fst _ _ _
  have hu₂ : u.left ≫ pullback.snd V.hom (g ≫ f) = s := pullback.lift_snd _ _ _
  have hv₁ : v.left ≫ pullback.fst (pullback.snd V.hom f) g = a.left := pullback.lift_fst _ _ _
  have hv₂ : v.left ≫ pullback.snd (pullback.snd V.hom f) g = s := pullback.lift_snd _ _ _
  have ha₁ : a.left ≫ pullback.fst V.hom f = x.left := pullback.lift_fst _ _ _
  have ha₂ : a.left ≫ pullback.snd V.hom f = s ≫ g := pullback.lift_snd _ _ _
  have hb₁ := MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := @AlgebraicGeometry.Etale) (Q := ⊤) g f V
  change b.left ≫ pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f =
    pullback.fst V.hom (g ≫ f) at hb₁
  apply Over.OverMorphism.ext
  change u.left ≫ b.left = v.left
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change ((u.left ≫ b.left) ≫ pullback.fst (pullback.snd V.hom f) g) ≫ pullback.fst V.hom f =
        (v.left ≫ pullback.fst (pullback.snd V.hom f) g) ≫ pullback.fst V.hom f
      calc
        _ = u.left ≫ (b.left ≫ pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f) := by simp only [Category.assoc]
        _ = x.left := by rw [hb₁]; exact hu₁
        _ = _ := (congrArg (fun q => q ≫ pullback.fst V.hom f) hv₁).trans ha₁ |>.symm
    · change ((u.left ≫ b.left) ≫ pullback.fst (pullback.snd V.hom f) g) ≫ pullback.snd V.hom f =
        (v.left ≫ pullback.fst (pullback.snd V.hom f) g) ≫ pullback.snd V.hom f
      calc
        _ = ((u.left ≫ b.left) ≫ pullback.snd (pullback.snd V.hom f) g) ≫ g := by rw [Category.assoc, pullback.condition, ← Category.assoc]
        _ = s ≫ g := by rw [Category.assoc u.left b.left, hb, hu₂]
        _ = _ := (congrArg (fun q => q ≫ pullback.snd V.hom f) hv₁).trans ha₂ |>.symm
  · change (u.left ≫ b.left) ≫ pullback.snd (pullback.snd V.hom f) g =
      v.left ≫ pullback.snd (pullback.snd V.hom f) g
    rw [Category.assoc, hb, hu₂, hv₂]

end WeilConjectures.CurveTrace.FrameClass.Monodromy
end

end
