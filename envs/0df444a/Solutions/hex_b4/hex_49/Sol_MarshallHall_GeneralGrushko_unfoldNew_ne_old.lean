-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldNew_ne_old
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:34.792427+00:00
-- url     : https://prove2.me/submissions/cdabcad6-ee81-4c2d-903c-ecc105e28200

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_49.hex_bc.Thm_MarshallHall_GeneralGrushko_unfoldOld_ne_new

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (a : V) : unfoldNew a ≠ unfoldOld a := by
  exact (unfoldOld_ne_new a).symm
end MarshallHall.GeneralGrushko
