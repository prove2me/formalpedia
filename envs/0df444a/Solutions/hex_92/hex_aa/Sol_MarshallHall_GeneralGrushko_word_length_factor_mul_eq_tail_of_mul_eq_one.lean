-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.word_length_factor_mul_eq_tail_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:00.539822+00:00
-- url     : https://prove2.me/submissions/5115b3ed-e286-4c67-a3c2-da914ad3bc02

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_8c.hex_6d.Thm_MarshallHall_GeneralGrushko_word_tail_of_factor_mul_eq_one

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H))
    (h : a * (Monoid.CoprodI.Word.equivPair b
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).head = 1) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)).toList.length =
      (Monoid.CoprodI.Word.equivPair b
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length := by
  rw [word_tail_of_factor_mul_eq_one a x h]
end MarshallHall.GeneralGrushko
