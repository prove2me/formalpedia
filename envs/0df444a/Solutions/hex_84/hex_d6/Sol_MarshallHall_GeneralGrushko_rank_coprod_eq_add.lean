-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_coprod_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:35:32.426215+00:00
-- url     : https://prove2.me/submissions/a0006b8b-8a69-480a-b431-09d74bb2a256

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_e4.hex_2a.Thm_MarshallHall_GeneralGrushko_hasReducedNullFold
import Theorems.hex_3d.hex_83.Thm_MarshallHall_GeneralGrushko_separated_generators_of_hasReducedNullFold
import Theorems.hex_03.hex_f1.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add_of_separated_reduction


set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H :=
  rank_coprod_eq_add_of_separated_reduction
    (separated_generators_of_hasReducedNullFold
      (hasReducedNullFold (G := G) (H := H)))
end MarshallHall.GeneralGrushko
