-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:54.714453+00:00
-- url     : https://prove2.me/submissions/5a5246b6-a8ca-419b-9a6d-77706f3e74ee

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_8`

Title: Even and odd geometric decomposition.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.8, p. 17, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_8.regularLocusIdentity`. `Entry_1_4_8.regularLocusIdentity` under `correctedDomain a q` (‖q‖<1, ‖a*q‖<1) and `DenominatorAdmissible b q` (the finite products (-b*q;q^2)_n and (-b*q^2;q^2)_n nonzero) is the printed identity left/(a*q;q)_infty = (-bq;q^2)_infty E + (-bq^2;q^2)_infty O. Node's hb (b*q^(j+1) ≠ -1 for all j) implies both admissibility families. Summability: `leftSeries_summable`,
`printedEvenSeries_summable`, `printedOddSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node writes 1/(aq)_infty * left; rnote writes left/(aq)_infty.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => (a * q) ^ (2 * n) /
        (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) ∧
      Summable (fun n : ℕ => (a * q) ^ (2 * n + 1) /
        (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) ∧
      1 / qPochInf (a * q) q *
          (∑' n : ℕ, qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
        qPochInf (-(b * q)) (q ^ 2) *
            (∑' n : ℕ, (a * q) ^ (2 * n) / (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) +
          qPochInf (-(b * q ^ 2)) (q ^ 2) *
            (∑' n : ℕ, (a * q) ^ (2 * n + 1) /
              (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) := by
  have htermL : (fun n : ℕ => qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_8.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_8.leftTerm
    rfl
  have htermE : (fun n : ℕ => (a * q) ^ (2 * n) /
      (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_8.printedEvenTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_8.printedEvenTerm
    ring
  have htermO : (fun n : ℕ => (a * q) ^ (2 * n + 1) /
      (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_8.printedOddTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_8.printedOddTerm
    ring
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_8.correctedDomain a q := ⟨hq, haq⟩
  have hden : RNotes.PartII.Chapter01.Entry_1_4_8.DenominatorAdmissible b q := by
    constructor
    · intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (-b * q) * (q ^ 2) ^ k = -(b * q ^ (2 * k + 1)) := by
        rw [← pow_mul]
        ring
      rw [hmul] at h
      have h' : b * q ^ (2 * k + 1) = -1 := by
        have := congrArg Neg.neg h
        simpa using this.symm
      exact hb (2 * k) h'
    · intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (-b * q ^ 2) * (q ^ 2) ^ k = -(b * q ^ (2 * k + 2)) := by
        rw [← pow_mul]
        ring
      rw [hmul] at h
      have h' : b * q ^ (2 * k + 1 + 1) = -1 := by
        have hh := congrArg Neg.neg h
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
        simpa using hh.symm
      exact hb (2 * k + 1) h'
  have hsumL : Summable (fun n : ℕ => qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_8.leftSeries_summable a b q hq
  have hsumE : Summable (fun n : ℕ => (a * q) ^ (2 * n) /
      (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) := by
    rw [htermE]
    exact RNotes.PartII.Chapter01.Entry_1_4_8.printedEvenSeries_summable a b q hsource hden
  have hsumO : Summable (fun n : ℕ => (a * q) ^ (2 * n + 1) /
      (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) := by
    rw [htermO]
    exact RNotes.PartII.Chapter01.Entry_1_4_8.printedOddSeries_summable a b q hsource hden
  have hval : 1 / qPochInf (a * q) q *
        (∑' n : ℕ, qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
      qPochInf (-(b * q)) (q ^ 2) *
          (∑' n : ℕ, (a * q) ^ (2 * n) /
            (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) +
        qPochInf (-(b * q ^ 2)) (q ^ 2) *
          (∑' n : ℕ, (a * q) ^ (2 * n + 1) /
            (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) := by
    rw [htermL, htermE, htermO]
    rw [show (-(b * q) : ℂ) = -b * q by ring,
      show (-(b * q ^ 2) : ℂ) = -b * q ^ 2 by ring]
    change (1 : ℂ) / qPochInf (a * q) q *
        RNotes.PartII.Chapter01.Entry_1_4_8.leftSeries a b q =
      qPochInf (-b * q) (q ^ 2) *
          RNotes.PartII.Chapter01.Entry_1_4_8.printedEvenSeries a b q +
        qPochInf (-b * q ^ 2) (q ^ 2) *
          RNotes.PartII.Chapter01.Entry_1_4_8.printedOddSeries a b q
    rw [show (1 : ℂ) / qPochInf (a * q) q *
        RNotes.PartII.Chapter01.Entry_1_4_8.leftSeries a b q =
      RNotes.PartII.Chapter01.Entry_1_4_8.leftSeries a b q /
        qPochInf (a * q) q by ring]
    change RNotes.PartII.Chapter01.Entry_1_4_8.statement a b q
    exact RNotes.PartII.Chapter01.Entry_1_4_8.regularLocusIdentity a b q hsource hden
  exact ⟨hsumL, hsumE, hsumO, hval⟩
