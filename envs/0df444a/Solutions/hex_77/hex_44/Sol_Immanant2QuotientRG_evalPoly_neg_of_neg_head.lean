-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_neg_of_neg_head
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:12:34.178879+00:00
-- url     : https://prove2.me/submissions/f20a7efa-d15a-43e0-9421-5d50c6679bcb

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_2f.hex_6d.Thm_Immanant2QuotientRG_nonpos_of_isNonposInt

open Immanant2QuotientRG

theorem solution (c : Int) (cs : List Int) (hc : c < 0)
    (hcs : allNonpos cs = true) (t : Nat) :
    evalPoly (c :: cs) (t : Int) < 0 := by
  have hnonpos : ∀ p, allNonpos p = true → evalPoly p (t : Int) ≤ 0 := by
    intro p hp
    induction p with
    | nil => exact Int.le_refl 0
    | cons a as ih =>
      simp only [allNonpos, Bool.and_eq_true] at hp
      simp only [evalPoly]
      have ha : a ≤ 0 := nonpos_of_isNonposInt a hp.1
      have hsub := ih hp.2
      have hneg : 0 ≤ (t : Int) * (-evalPoly as (t : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg t) (Int.neg_nonneg_of_nonpos hsub)
      have hmul : (t : Int) * (-evalPoly as (t : Int)) = -((t : Int) * evalPoly as (t : Int)) :=
        Int.mul_neg (t : Int) (evalPoly as (t : Int))
      rw [hmul] at hneg
      have hprod : (t : Int) * evalPoly as (t : Int) ≤ 0 := Int.nonpos_of_neg_nonneg hneg
      exact Int.add_nonpos ha hprod
  simp only [evalPoly]
  have hsub := hnonpos cs hcs
  have hneg : 0 ≤ (t : Int) * (-evalPoly cs (t : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg t) (Int.neg_nonneg_of_nonpos hsub)
  have hmul : (t : Int) * (-evalPoly cs (t : Int)) = -((t : Int) * evalPoly cs (t : Int)) :=
    Int.mul_neg (t : Int) (evalPoly cs (t : Int))
  rw [hmul] at hneg
  have hprod : (t : Int) * evalPoly cs (t : Int) ≤ 0 := Int.nonpos_of_neg_nonneg hneg
  exact Int.add_neg_of_neg_of_nonpos hc hprod
