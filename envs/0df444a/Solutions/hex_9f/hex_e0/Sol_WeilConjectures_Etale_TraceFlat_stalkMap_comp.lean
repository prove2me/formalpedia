-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.stalkMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:42.300439+00:00
-- url     : https://prove2.me/submissions/6b200e84-e223-4c2f-a214-b565e8de7e2f

import Mathlib
import Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.stalkMap_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.liftPt_comp from Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.CurveTrace.Trace.IteratedBaseChange

namespace WeilConjectures.Etale.TraceFlat
open private liftPt_comp from Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Z)
  (t : FibPt (f ≫ g) s)

set_option quotPrecheck false in
local notation "u" => (⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩ : FibPt g s)
set_option quotPrecheck false in
local notation "w" => (⟨t.val, rfl⟩ : FibPt f (t.val ≫ f))
local notation "bc" => smallEtaleBaseChange
local notation "PF" => smallEtalePushforward

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of pushforwards along a composite -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf X) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePushforwardComp f g).hom.app G) ≫
      stalkMap (f ≫ g) s G t =
    stalkMap g s ((PF f).obj G) u ≫ stalkMap f (t.val ≫ f) G w := by
  let pt := Scheme.pointSmallEtale s
  let H := (PF g).obj ((PF f).obj G)
  let J := (PF (f ≫ g)).obj G
  let c : H ⟶ J := (smallEtalePushforwardComp f g).hom.app G
  change pt.sheafFiber.map c ≫ _ = _
  apply pt.presheafFiber_hom_ext
  intro V x
  let k : (bc (f ≫ g)).obj V ⟶ (bc f).obj ((bc g).obj V) :=
    namedSplit f g V
  change pt.toPresheafFiber V x H.obj ≫ pt.presheafFiber.map c.hom ≫ _ =
    pt.toPresheafFiber V x H.obj ≫ _
  have h₁ := pt.toPresheafFiber_naturality_assoc c.hom V x (stalkMap (f ≫ g) s G t)
  have h₂ := toPresheafFiber_stalkMap (f ≫ g) s G t V x
  have h₃ := toPresheafFiber_stalkMap_assoc g s ((PF f).obj G) u V x
    (stalkMap f (t.val ≫ f) G w)
  have h₄ := toPresheafFiber_stalkMap f (t.val ≫ f) G w ((bc g).obj V) (liftPt g s u x)
  refine (h₁.trans (congrArg (fun a ↦ c.hom.app (op V) ≫ a) h₂)).trans
    (Eq.trans ?_ (h₃.trans h₄).symm)
  have hc : c.hom.app (op V) = G.obj.map k.op :=
    smallEtalePushforwardComp_hom_app_app f g G V
  rw [hc]
  change G.obj.map k.op ≫ (Scheme.pointSmallEtale t.val).toPresheafFiber
      ((bc (f ≫ g)).obj V) (liftPt (f ≫ g) s t x) G.obj =
    (Scheme.pointSmallEtale t.val).toPresheafFiber ((bc f).obj ((bc g).obj V))
      (liftPt f (t.val ≫ f) w (liftPt g s u x)) G.obj
  exact ((Scheme.pointSmallEtale t.val).toPresheafFiber_w k (liftPt (f ≫ g) s t x) G.obj).trans
    (congrArg (fun y ↦ (Scheme.pointSmallEtale t.val).toPresheafFiber _ y G.obj)
      (liftPt_comp f g s t x))

end WeilConjectures.Etale.TraceFlat
end

end
