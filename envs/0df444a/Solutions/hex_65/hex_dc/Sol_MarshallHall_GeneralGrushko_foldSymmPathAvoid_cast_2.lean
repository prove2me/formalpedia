-- Prove2me | solution 2 for MarshallHall.GeneralGrushko.foldSymmPathAvoid_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:20:25.898977+00:00
-- url     : https://prove2.me/submissions/66ad0589-f780-4cf2-bfb3-83eebab39176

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
theorem solution {e₀ : AllArrow (V := V)}
    {x y x' y' : Symmetrify V} (hx : x = x') (hy : y = y')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    foldSymmPathAvoid e₀ (p.cast hx hy) ↔ foldSymmPathAvoid e₀ p := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold foldSymmPathAvoid; try unfold p.cast; first | tauto | simp_all | grind | aesop)
