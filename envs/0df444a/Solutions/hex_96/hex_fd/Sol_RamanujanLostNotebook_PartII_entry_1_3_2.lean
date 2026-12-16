-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:41.253969+00:00
-- url     : https://prove2.me/submissions/78eeb99d-87ce-4b7e-b405-3fad19cd191e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_3_2`

Title: Gaussian summation with a parameter quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.3.2, p. 13, eq. (1.3.13).
Follows from: `RNotes.PartII.Chapter01.Entry_1_3_2.regularLocus`. rnote `Entry_1_3_2.regularLocus` under `literalDomain` (‖q‖<1, a≠0, all (b*q;q)_n ≠ 0) states exactly sum literalTerm = (-a*q;q)_infty/(b*q;q)_infty with (b*q;q)_infty ≠ 0; summability is `literalTerm_summable`. Node's hb (b*q^(j+1) ≠ 1) is `DenominatorAdmissible b q`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Exponent q^(n(n+1)/2) is `RNotesQseries.triangular n`, defined as n*(n+1)/2 (natural-number division): identical.
Difference: Node states the equation as (-a*q)_infty/(b*q)_infty = sum; rnote as sum = quotient (symmetric).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (b * q) q n)) ∧
      qPochInf (-(a * q)) q / qPochInf (b * q) q =
        (∑' n : ℕ, qPoch (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
          (qPoch q q n * qPoch (b * q) q n)) := by
  have hterm : (fun n : ℕ => qPoch (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (b * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm a b q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hden : RNotes.PartII.Chapter01.Entry_1_3_2.DenominatorAdmissible b q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : b * q ^ (k + 1) = 1 := by
      calc
        b * q ^ (k + 1) = (b * q) * q ^ k := by
          rw [pow_succ]
          ring
        _ = 1 := h.symm
    exact hb k h'
  have hreg := RNotes.PartII.Chapter01.Entry_1_3_2.regularLocus a b q ⟨hq, ha, hden⟩
  constructor
  · rw [hterm]
    exact RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm_summable a b q hq ha hden
  · rw [hterm]
    change qPochInf (-(a * q)) q / qPochInf (b * q) q =
      ∑' n : ℕ, RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm a b q n
    have hinfL : qPochInf (-(a * q)) q = RNotes.qPochhammerInfinity (-(a * q)) q := rfl
    have hinfR : qPochInf (b * q) q = RNotes.qPochhammerInfinity (b * q) q := rfl
    have harg : (-(a * q) : ℂ) = -a * q := by ring
    rw [hinfL, hinfR, harg]
    exact hreg.2.symm
