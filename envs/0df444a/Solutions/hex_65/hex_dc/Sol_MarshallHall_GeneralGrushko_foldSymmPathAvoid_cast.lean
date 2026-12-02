-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldSymmPathAvoid_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:33.551739+00:00
-- url     : https://prove2.me/submissions/e71e55c3-7b6b-4604-8817-d6e990c5f96e

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {e₀ : AllArrow (V := V)}
    {x y x' y' : Symmetrify V} (hx : x = x') (hy : y = y')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    foldSymmPathAvoid e₀ (p.cast hx hy) ↔ foldSymmPathAvoid e₀ p := by
  subst_vars
  rfl
end MarshallHall.GeneralGrushko
