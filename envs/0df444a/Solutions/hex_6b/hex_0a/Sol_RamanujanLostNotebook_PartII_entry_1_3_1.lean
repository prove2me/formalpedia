-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:28.969741+00:00
-- url     : https://prove2.me/submissions/17abb326-a619-474d-ba0b-9bff556459e5

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_3_1`

Title: q-Gauss product quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.3.1, p. 12, eq. (1.3.8).
Follows from: `RNotes.PartII.Chapter01.QGauss.regularLocus`. rnote `QGauss.regularLocus` is the same q-Gauss quotient identity, proved. Its series `term a b c q n` is (1/b;q)_n (1/c;q)_n/((a;q)_n (q;q)_n) (a*b*c)^n; it gives (a*b*c;q)_infty ≠ 0, (a*b;q)_infty ≠ 0 and (a*c)_infty/(a*b*c)_infty = (a)_infty/(a*b)_infty * series. Summability: `QGauss.seriesSummable`. The extra hypotheses of rnote (nonvanishing of the two infinite products and denominator admissibility
of a) all follow from the node's: ‖a*b*c‖<1 and ‖q‖<1 give (a*b*c;q)_infty ≠ 0 (rnote lemma `qPochhammerInfinity_ne_zero_of_norm_lt_one`), a*b*q^k ≠ 1 gives (a*b;q)_infty ≠ 0, and a*q^k ≠ 1 is `DenominatorAdmissible a q`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote states b*c ≠ 0 once; node has b ≠ 0 and c ≠ 0 separately (equivalent).
Difference: rnote's conclusion bundles nonvanishing of (a*b*c;q)_infty and (a*b;q)_infty; the node just states the equation (division is then Lean's total division with nonzero denominators).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b c q : ℂ) (hq : ‖q‖ < 1) (habc : ‖a * b * c‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ha : ∀ k : ℕ, a * q ^ k ≠ 1) (hab : ∀ k : ℕ, a * b * q ^ k ≠ 1) :
    Summable (fun n : ℕ => qPoch (1 / b) q n * qPoch (1 / c) q n /
        (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) ∧
      qPochInf (a * c) q / qPochInf (a * b * c) q =
        qPochInf a q / qPochInf (a * b) q *
          (∑' n : ℕ, qPoch (1 / b) q n * qPoch (1 / c) q n /
            (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) := by
  have hterm : (fun n : ℕ => qPoch (1 / b) q n * qPoch (1 / c) q n /
        (qPoch a q n * qPoch q q n) * (a * b * c) ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter01.QGauss.term a b c q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.QGauss.term
    rfl
  have hden : RNotes.PartII.Chapter01.QGauss.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    exact ha k h.symm
  have hden_ab : RNotes.PartII.Chapter01.QGauss.DenominatorAdmissible (a * b) q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    exact hab k h.symm
  have hsource : RNotes.PartII.Chapter01.QGauss.sourceDomain a b c q :=
    ⟨hq, ⟨habc, mul_ne_zero hb hc⟩⟩
  have hsumL : Summable (fun n : ℕ => qPoch (1 / b) q n * qPoch (1 / c) q n /
      (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) := by
    rw [hterm]
    exact RNotes.PartII.Chapter01.QGauss.seriesSummable a b c q hsource hden
  have hhabc : RNotes.qPochhammerInfinity (a * b * c) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (a * b * c) q habc hq
  have hhab : RNotes.qPochhammerInfinity (a * b) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * b) q hq hden_ab
  have hval : qPochInf (a * c) q / qPochInf (a * b * c) q =
      qPochInf a q / qPochInf (a * b) q *
        (∑' n : ℕ, qPoch (1 / b) q n * qPoch (1 / c) q n /
          (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) := by
    rw [hterm]
    change RNotes.qPochhammerInfinity (a * c) q /
        RNotes.qPochhammerInfinity (a * b * c) q =
      RNotes.qPochhammerInfinity a q / RNotes.qPochhammerInfinity (a * b) q *
        RNotes.PartII.Chapter01.QGauss.series a b c q
    exact (RNotes.PartII.Chapter01.QGauss.regularLocus a b c q hsource hden
      hhabc hhab).2.2
  exact ⟨hsumL, hval⟩
