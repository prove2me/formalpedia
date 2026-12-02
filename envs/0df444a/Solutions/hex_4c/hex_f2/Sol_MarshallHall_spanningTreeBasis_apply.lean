-- Prove2me | solution 1 for MarshallHall.spanningTreeBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:07:01.394161+00:00
-- url     : https://prove2.me/submissions/5d75994a-2895-4505-861c-ff062c70f762

import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic
import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
namespace MarshallHall
theorem _root_.solution {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)))
    [Arborescence T]
    (e : ((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ :
      Set (Quiver.Total (IsFreeGroupoid.Generators G)))) :
    (spanningTreeBasis T) e = IsFreeGroupoid.SpanningTree.loopOfHom T
      (IsFreeGroupoid.of e.val.hom) := by
  unfold spanningTreeBasis
  dsimp [FreeGroupBasis.ofUniqueLift, FreeGroupBasis.ofLift, FreeGroupBasis.instFunLike]
  change FreeGroup.lift
      (fun e => IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e.val.hom))
      (FreeGroup.of e) = _
  simp
end MarshallHall
