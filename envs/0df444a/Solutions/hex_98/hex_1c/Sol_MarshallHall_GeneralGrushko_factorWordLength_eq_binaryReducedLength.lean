-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_eq_binaryReducedLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:28.585232+00:00
-- url     : https://prove2.me/submissions/8ce7c8d9-f0c6-4aff-92d6-fe62cce7e4a1

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_bd.hex_c8.Thm_MarshallHall_GeneralGrushko_binaryReducedLength_le_factorWordLength
import Theorems.hex_8f.hex_6f.Thm_MarshallHall_GeneralGrushko_factorWordLength_le_binaryReducedLength

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x : G ∗ H) :
    factorWordLength x = binaryReducedLength x :=
  le_antisymm (factorWordLength_le_binaryReducedLength x)
    (binaryReducedLength_le_factorWordLength x)
end MarshallHall.GeneralGrushko
