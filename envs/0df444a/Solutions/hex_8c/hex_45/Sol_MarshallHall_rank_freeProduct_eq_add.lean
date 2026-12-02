-- Prove2me | solution 1 for MarshallHall.rank_freeProduct_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:36:16.068716+00:00
-- url     : https://prove2.me/submissions/d763f7cf-6fb4-497a-89a9-ba3027e1c48e

import Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Definitions.hex_8b.hex_d5.Def_MarshallHall
import Theorems.hex_84.hex_d6.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add


set_option autoImplicit true
universe u
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H :=
  GeneralGrushko.rank_coprod_eq_add
end MarshallHall
