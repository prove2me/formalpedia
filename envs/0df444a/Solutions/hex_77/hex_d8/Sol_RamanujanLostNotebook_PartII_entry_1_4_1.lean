-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:46.746701+00:00
-- url     : https://prove2.me/submissions/0f9538de-cf14-4a2f-9ff5-080f8ee2c4a2

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_c5.hex_18.Def_RNotes_PartII_Chapter01_Entry_1_4_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_1`

Title: Mixed-base Heine transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.1, p. 14, eq. (1.4.1).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_1.regularLocus`. `Entry_1_4_1.regularLocus` (with `leftSeries_summable`, `rightSeries_summable`) states the node's identity: (aq)_infty (cq;q^2)_infty/((-bq)_infty (kq^2;q^2)_infty) * left = right, with the denominators shown nonzero. Node hypotheses (0<‖aq‖<1, 0<‖k‖<1, c*q^(2j+1) ≠ 1, b*q^(j+1) ≠ -1) are rnote's `sourceDomain` and `DenominatorAdmissible b c q`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote writes the parameter -b*q/a; node writes -(b*q/a): equal.
Difference: Node places the quotient of products as a prefactor on the left series equal to the right series; rnote's `regularLocusStatement` is the same equation.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b c k q : ℂ) (hq : ‖q‖ < 1)
    (haq0 : 0 < ‖a * q‖) (haq : ‖a * q‖ < 1) (hk0 : 0 < ‖k‖) (hk : ‖k‖ < 1)
    (hc : ∀ j : ℕ, c * q ^ (2 * j + 1) ≠ 1) (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
        (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) ∧
      Summable (fun n : ℕ => qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) ∧
      qPochInf (a * q) q * qPochInf (c * q) (q ^ 2) /
          (qPochInf (-(b * q)) q * qPochInf (k * q ^ 2) (q ^ 2)) *
          (∑' n : ℕ, qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
            (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) =
        (∑' n : ℕ, qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) := by
  have htermL : (fun n : ℕ => qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
        (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_1.leftTerm a b c k q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_1.leftTerm
    ring
  have htermR : (fun n : ℕ => qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_1.rightTerm a b c k q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_1.rightTerm
    ring
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_1.sourceDomain a k q :=
    ⟨hq, haq0, haq, hk0, hk⟩
  have hden : RNotes.PartII.Chapter01.Entry_1_4_1.DenominatorAdmissible b c q := by
    constructor
    · intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (c * q) * (q ^ 2) ^ k = c * q ^ (2 * k + 1) := by
        rw [← pow_mul]
        ring
      rw [hmul] at h
      exact hc k h.symm
    · intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (-b * q) * q ^ k = -(b * q ^ (k + 1)) := by
        rw [pow_succ]
        ring
      rw [hmul] at h
      have h' : b * q ^ (k + 1) = -1 := by
        have := congrArg Neg.neg h
        simpa using this.symm
      exact hb k h'
  have hsumL : Summable (fun n : ℕ => qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
        (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_1.leftSeries_summable a b c k q hsource hden
  have hsumR : Summable (fun n : ℕ => qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_1.rightSeries_summable a b c k q hsource hden
  have hval : qPochInf (a * q) q * qPochInf (c * q) (q ^ 2) /
          (qPochInf (-(b * q)) q * qPochInf (k * q ^ 2) (q ^ 2)) *
          (∑' n : ℕ, qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
            (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) =
        (∑' n : ℕ, qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) := by
    rw [htermL, htermR]
    rw [show (-(b * q) : ℂ) = -b * q by ring]
    exact (RNotes.PartII.Chapter01.Entry_1_4_1.regularLocus a b c k q hsource hden).2.2
  exact ⟨hsumL, hsumR, hval⟩
