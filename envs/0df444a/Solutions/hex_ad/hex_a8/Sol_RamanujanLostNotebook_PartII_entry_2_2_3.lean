-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:57.869475+00:00
-- url     : https://prove2.me/submissions/308a94d5-79f1-4296-b922-0b13d2b5d59b

import Definitions.hex_2d.hex_f3.Def_RamanujanLostNotebook_PartII_ch02_ch02ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_cd.hex_1e.Def_RNotes_PartII_Chapter02_Entry_2_2_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_2_3`

Title: A transformation retaining a common infinite-product factor.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.3, p. 46.
Follows from: `RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity`. rnote proves the equality of the two extended series for arbitrary a, b, c and norm q < 1. The node's product-times-series conclusion follows by multiplying by (a q;q)_infinity.
Difference: The node's left and right numerators match rnote's scaled finite products term by term.
Difference: Summability of the two extended series is not exported as a lemma; it follows from doubleTerm_summable plus row and antidiagonal sums.
Difference: Multipliable of the infinite products comes from the Foundation convergence lemma, not from this module.
Difference: The node's exponents are written as n*(n+1)/2 with natural-number division; rnote uses the triangular-number function, which is the same quantity.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b c q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => 1 - (a * q) * q ^ k) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-b * q) * q ^ n) * q ^ k)) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-c * q) * q ^ n) * q ^ k)) ∧
    ∃ s t : ℂ,
      HasSum (fun n : ℕ =>
        qPochInf ((-c * q) * q ^ n) q *
          ch02ScaledPoch b (-a * q) q n *
          q ^ (n * (n + 1) / 2) / qPoch q q n) s ∧
      HasSum (fun n : ℕ =>
        qPochInf ((-b * q) * q ^ n) q *
          qPochInf ((-c * q) * q ^ n) q *
          ch02ScaledPoch a (b * c) q n *
          q ^ (n ^ 2 + n) / qPoch q q n) t ∧
      qPochInf (a * q) q * s = qPochInf (a * q) q * t := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_2_3.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  have hA : Multipliable (fun k : ℕ => 1 - (a * q) * q ^ k) :=
    (RNotes.qPochhammer_converges (a * q) q hq).multipliable
  have hB : ∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-b * q) * q ^ n) * q ^ k) := by
    intro n
    exact (RNotes.qPochhammer_converges ((-b * q) * q ^ n) q hq).multipliable
  have hC : ∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-c * q) * q ^ n) * q ^ k) := by
    intro n
    exact (RNotes.qPochhammer_converges ((-c * q) * q ^ n) q hq).multipliable
  refine ⟨hA, hB, hC, ?_⟩
  -- The node's left summand is rnote's leftExtendedTerm.
  have hleftTerm : ∀ n : ℕ,
      qPochInf ((-c * q) * q ^ n) q * ch02ScaledPoch b (-a * q) q n *
        q ^ (n * (n + 1) / 2) / qPoch q q n
        = RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm a b c q n := by
    intro n
    rw [RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm,
      RNotes.PartII.Chapter02.Entry_2_2_3.leftNumerator]
    have hscaled : ch02ScaledPoch b (-a * q) q n =
        RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (a * q) q n := by
      unfold ch02ScaledPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
      apply Finset.prod_congr rfl
      intro k hk
      ring
    rw [hscaled, hqPoch]
    simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
      RNotesQseries.triangular]
  -- The node's right summand is rnote's rightExtendedTerm.
  have hrightTerm : ∀ n : ℕ,
      qPochInf ((-b * q) * q ^ n) q * qPochInf ((-c * q) * q ^ n) q *
        ch02ScaledPoch a (b * c) q n * q ^ (n ^ 2 + n) / qPoch q q n
        = RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm a b c q n := by
    intro n
    rw [RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm,
      RNotes.PartII.Chapter02.Entry_2_2_3.rightNumerator]
    have hscaled : ch02ScaledPoch a (b * c) q n =
        RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n := by
      unfold ch02ScaledPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
      apply Finset.prod_congr rfl
      intro k hk
      ring
    rw [hscaled, hqPoch]
    simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  -- Summability of the right series, from the row sums of the double kernel.
  have hsumR : HasSum (fun n : ℕ =>
      qPochInf ((-b * q) * q ^ n) q * qPochInf ((-c * q) * q ^ n) q *
        ch02ScaledPoch a (b * c) q n * q ^ (n ^ 2 + n) / qPoch q q n)
      (RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedSeries a b c q) := by
    have hdouble := RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm_summable a b c q hq'
    have hiter : HasSum (fun n : ℕ =>
        ∑' m : ℕ, RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q n m)
        (∑' p : ℕ × ℕ,
          RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2) :=
      hdouble.hasSum.prod_fiberwise fun n => (hdouble.prod_factor n).hasSum
    have hrow : HasSum (fun n : ℕ =>
        RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm a b c q n)
        (∑' p : ℕ × ℕ,
          RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2) :=
      hiter.congr_fun fun n =>
        (RNotes.PartII.Chapter02.Entry_2_2_3.row_eq a b c q n hq').symm
    rw [RNotes.PartII.Chapter02.Entry_2_2_3.doubleSeries_eq_rightExtendedSeries a b c q hq'] at hrow
    exact hrow.congr_fun fun n => hrightTerm n
  -- Summability of the left series, from the antidiagonal sums of the double kernel.
  have hsumL : HasSum (fun n : ℕ =>
      qPochInf ((-c * q) * q ^ n) q * ch02ScaledPoch b (-a * q) q n *
        q ^ (n * (n + 1) / 2) / qPoch q q n)
      (RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedSeries a b c q) := by
    have hdouble := RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm_summable a b c q hq'
    let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
    have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
        RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
          (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) :=
      e.summable_iff.mpr hdouble
    have hrow : HasSum (fun k : ℕ =>
        ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
            (p : ℕ × ℕ).1 (p : ℕ × ℕ).2)
        (∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
            (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) :=
      HasSum.sigma hsigma.hasSum fun k => (hsigma.sigma_factor k).hasSum
    have hrow' : HasSum (fun k : ℕ =>
        RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm a b c q k)
        (∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
            (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
      refine hrow.congr_fun ?_
      intro k
      rw [tsum_fintype]
      rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2)]
      exact (RNotes.PartII.Chapter02.Entry_2_2_3.antidiagonalSum_eq_leftExtendedTerm a b c q k hq').symm
    have heq : (∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
        RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
          (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) =
        ∑' p : ℕ × ℕ, RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2 := by
      change (∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
        RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q
          (e x).1 (e x).2) =
        ∑' p : ℕ × ℕ, RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2
      exact e.tsum_eq (fun p : ℕ × ℕ =>
        RNotes.PartII.Chapter02.Entry_2_2_3.doubleTerm a b c q p.1 p.2)
    rw [heq] at hrow'
    rw [RNotes.PartII.Chapter02.Entry_2_2_3.doubleSeries_eq_leftExtendedSeries a b c q hq'] at hrow'
    exact hrow'.congr_fun fun n => hleftTerm n
  refine ⟨_, _, hsumL, hsumR, ?_⟩
  have hid := RNotes.PartII.Chapter02.Entry_2_2_3.correctedIdentity a b c q hq'
  rw [RNotes.PartII.Chapter02.Entry_2_2_3.correctedStatement] at hid
  rw [hid]
