-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedLength_le_factorWordLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:52.523899+00:00
-- url     : https://prove2.me/submissions/ee1f49c7-c281-432a-9e45-46c0b5bd0a3a

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_82.hex_7c.Thm_MarshallHall_GeneralGrushko_binaryReducedLength_factorWordProd_le
import Theorems.hex_6e.hex_d3.Thm_MarshallHall_GeneralGrushko_factorWordLength_spec


set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x : G ∗ H) :
    binaryReducedLength (G := G) (H := H) x ≤ factorWordLength x := by
  obtain ⟨u, hu, hux⟩ := factorWordLength_spec x
  calc
    binaryReducedLength x = binaryReducedLength (factorWordProd u) :=
      (congrArg binaryReducedLength hux).symm
    _ ≤ u.length := binaryReducedLength_factorWordProd_le u
    _ = factorWordLength x := hu
end MarshallHall.GeneralGrushko
