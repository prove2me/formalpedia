-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.word_length_mul_left_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:35.967435+00:00
-- url     : https://prove2.me/submissions/18eb67d2-cfe1-43eb-a546-0a576be25d0f

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_bc.hex_bd.Thm_MarshallHall_GeneralGrushko_word_length_rcons_le
import Theorems.hex_e4.hex_53.Thm_MarshallHall_GeneralGrushko_word_pair_tail_length_le
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {b : Bool} (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H)) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
      (Monoid.CoprodI.of a * x)).toList.length ≤
      (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).toList.length + 1 := by
  classical
  let e := Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
  have he : e (Monoid.CoprodI.of a * x) = Monoid.CoprodI.of a • e x := by
    apply e.symm.injective
    calc
      e.symm (e (Monoid.CoprodI.of a * x)) = Monoid.CoprodI.of a * x :=
        e.symm_apply_apply _
      _ = Monoid.CoprodI.of a * e.symm (e x) := by
        rw [e.symm_apply_apply]
      _ = e.symm (Monoid.CoprodI.of a • e x) := by
        change Monoid.CoprodI.of a * Monoid.CoprodI.Word.prod (e x) =
          Monoid.CoprodI.Word.prod (Monoid.CoprodI.of a • e x)
        rw [Monoid.CoprodI.Word.prod_smul]
  rw [he]
  let q : Monoid.CoprodI.Word.Pair (binaryFamily G H) b :=
    { Monoid.CoprodI.Word.equivPair b (e x) with
      head := a * (Monoid.CoprodI.Word.equivPair b (e x)).head }
  have hq : Monoid.CoprodI.of a • e x = Monoid.CoprodI.Word.rcons q := by
    rw [← Monoid.CoprodI.Word.smul_eq_of_smul]
    simpa [q] using
      (Monoid.CoprodI.Word.smul_def (M := binaryFamily G H) a (e x))
  rw [hq]
  have htail := word_pair_tail_length_le (G := G) (H := H) (b := b) (e x)
  have htail' : q.tail.toList.length ≤ (e x).toList.length := by
    simpa [q] using htail
  exact (word_length_rcons_le (G := G) (H := H) q).trans
    (Nat.add_le_add_right htail' 1)
end MarshallHall.GeneralGrushko
