-- Prove2me | solution 1 for MarshallHall.symPathHom_forget_cast_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:10:48.502168+00:00
-- url     : https://prove2.me/submissions/d6090036-5453-4017-bd7c-e8ca5ff00b66

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    {G : Type u} [Groupoid G] [IsFreeGroupoid G]
    {P : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    {a a' b b' : P} {R : Type u}
    (f : ∀ {x y : G}, (x ⟶ y) → R)
    (p : @Path P P.quiver a b) (ha : a = a') (hb : b = b') :
    f (symPathHom (G := G)
      (forgetSubquiverPath (P := P) (p.cast ha hb))) =
    f (symPathHom (G := G)
      (forgetSubquiverPath (P := P) p)) := by
  cases ha
  cases hb
  rfl
end MarshallHall
