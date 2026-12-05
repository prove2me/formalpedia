-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.sheafIso_section_square_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:08.067284+00:00
-- url     : https://prove2.me/submissions/f279acd0-a012-4c3c-a061-1d04b478315b

import Mathlib
import Definitions.hex_6b.hex_8e.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.sheafIso_section_square_cancel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

universe u v w

/-- Reading a map of sheaves through isomorphisms on sections -/
theorem _root_.solution
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J Ab.{w}}
    (k : A ⟶ B) (hP : A ≅ A') (hQ : B ≅ B') (g : A' ⟶ B')
    (hk : k ≫ hQ.hom = hP.hom ≫ g) (U : C)
    (x : ToType (A.obj.obj (op U))) (y : ToType (B.obj.obj (op U)))
    (hsec : g.hom.app (op U) (hP.hom.hom.app (op U) x) =
      hQ.hom.hom.app (op U) y) :
    k.hom.app (op U) x = y := by
  have hnat := congrArg (fun t : A ⟶ B' ↦ t.hom) hk
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op U)) x
  change hQ.hom.hom.app (op U) (k.hom.app (op U) x) =
    g.hom.app (op U) (hP.hom.hom.app (op U) x) at hx
  have hxy := hx.trans hsec
  have hi := NatTrans.congr_app
    (congrArg (fun t : B ⟶ B ↦ t.hom) hQ.hom_inv_id) (op U)
  change hQ.hom.hom.app (op U) ≫ hQ.inv.hom.app (op U) = 𝟙 _ at hi
  have hc := congrArg (fun t ↦ hQ.inv.hom.app (op U) t) hxy
  change (hQ.hom.hom.app (op U) ≫ hQ.inv.hom.app (op U)) (k.hom.app (op U) x) =
    (hQ.hom.hom.app (op U) ≫ hQ.inv.hom.app (op U)) y at hc
  rw [hi] at hc
  exact hc

end WeilConjectures.PoincareDuality.TraceFK
end

end
