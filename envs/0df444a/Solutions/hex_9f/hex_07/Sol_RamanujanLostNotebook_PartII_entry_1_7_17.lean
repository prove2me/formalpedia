-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_17
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:41.203598+00:00
-- url     : https://prove2.me/submissions/fb2ddc19-29f0-4bff-8b8e-747df1a871da

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_e9.Def_RNotes_PartII_Chapter01_Entry_1_7_17
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_17`

Title: Quadratic product with symmetric inverse powers.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.17, p. 40, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_17.relationToSource`. `Entry_1_7_17.relationToSource` (for ‖q‖<1, q≠0) gives `printedStatement a b q`: phi a q * phi b q = printedRightSeries, where printedProduct is prod_(r<n)(a + b*q^(n-r)/q^(r+1)); `identity` gives the homogeneous version for all q in the disk. Summability from `phiTerm`-lemmas of Entry 1.7.16 (`Entry_1_7_16.phiTerm_summable`, `doubleTerm_summable`) with x=y=q.
Difference: Node writes the product with zpow exponents q^((n:ℤ)-1-2i); rnote uses the quotient q^(n-r)/q^(r+1) (equal for q ≠ 0): one rewriting step.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node has q ≠ 0 as hypothesis, matching rnote's `hq0` in `relationToSource`.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ =>
      (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
        q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ,
        (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
          q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
  have hterm1 : (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm
    rw [RNotesQseries.triangular]
  have hterm2 : (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm
    rw [RNotesQseries.triangular]
  have hprinted : RNotes.PartII.Chapter01.Entry_1_7_16.PrintedDomain q q := by
    change ‖q * q‖ < 1
    rw [norm_mul]
    nlinarith [norm_nonneg q, hq]
  have hsum1 : Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [hterm1]
    simpa only [RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm_eq_entry_1_7_16] using
      RNotes.PartII.Chapter01.Entry_1_7_16.phiTerm_summable a q q hq hprinted
  have hsum2 : Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [hterm2]
    simpa only [RNotes.PartII.Chapter01.Entry_1_7_17.phiTerm_eq_entry_1_7_16] using
      RNotes.PartII.Chapter01.Entry_1_7_16.phiTerm_summable b q q hq hprinted
  have hfactor (n i : ℕ) (hi : i < n) :
      q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = q ^ (n - i) / q ^ (i + 1) := by
    rw [show (n : ℤ) - 1 - 2 * (i : ℤ) =
        ((n - i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) by omega]
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  have hprod (n : ℕ) :
      (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) =
        RNotes.PartII.Chapter01.Entry_1_7_17.printedProduct a b q n := by
    unfold RNotes.PartII.Chapter01.Entry_1_7_17.printedProduct
    apply Finset.prod_congr rfl
    intro i hi
    rw [hfactor n i (Finset.mem_range.mp hi)]
    ring
  have hterm3 : (fun n : ℕ =>
        (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
          q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_17.rightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    rw [RNotes.PartII.Chapter01.Entry_1_7_17.rightTerm,
      ← RNotes.PartII.Chapter01.Entry_1_7_17.printedProduct_mul_triangularPower
        a b q n hq0]
    rw [show n * (n + 1) / 2 = RNotesQseries.triangular n by
      rw [RNotesQseries.triangular]]
    rw [hprod n]
  have hcorr : RNotes.PartII.Chapter01.Entry_1_7_16.CorrectedDomain q q := ⟨hq, hq⟩
  have hdouble := RNotes.PartII.Chapter01.Entry_1_7_16.doubleTerm_summable a b q q hcorr
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun z : Σ n : ℕ,
      Finset.HasAntidiagonal.antidiagonal n =>
        RNotes.PartII.Chapter01.Entry_1_7_16.doubleTerm a b q q
          (z.2 : ℕ × ℕ).1 (z.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hdouble
  have hright0 : Summable (fun n : ℕ =>
      ∑' p : Finset.HasAntidiagonal.antidiagonal n,
        RNotes.PartII.Chapter01.Entry_1_7_16.doubleTerm a b q q
          (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) :=
    hsigma.sigma
  have hright : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_7_16.rightTerm a b q q n) := by
    refine hright0.congr ?_
    intro n
    simp only [tsum_fintype, Finset.univ_eq_attach]
    rw [Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
      (fun x : ℕ × ℕ =>
        RNotes.PartII.Chapter01.Entry_1_7_16.doubleTerm a b q q x.1 x.2)]
    exact RNotes.PartII.Chapter01.Entry_1_7_16.antidiagonalSum_eq_rightTerm
      a b q q n hcorr
  have hsum3 : Summable (fun n : ℕ =>
      (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
        q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [hterm3]
    simpa only [RNotes.PartII.Chapter01.Entry_1_7_17.rightTerm_eq_entry_1_7_16] using hright
  have hval : (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) /
        qPoch (q ^ 2) (q ^ 2) n) *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) /
          qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ,
        (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
          q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [show (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) /
          qPoch (q ^ 2) (q ^ 2) n) =
        RNotes.PartII.Chapter01.Entry_1_7_17.phi a q by
      rw [RNotes.PartII.Chapter01.Entry_1_7_17.phi]
      exact tsum_congr (fun n => congrFun hterm1 n)]
    rw [show (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) /
          qPoch (q ^ 2) (q ^ 2) n) =
        RNotes.PartII.Chapter01.Entry_1_7_17.phi b q by
      rw [RNotes.PartII.Chapter01.Entry_1_7_17.phi]
      exact tsum_congr (fun n => congrFun hterm2 n)]
    rw [show (∑' n : ℕ,
          (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
            q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) =
        RNotes.PartII.Chapter01.Entry_1_7_17.rightSeries a b q by
      rw [RNotes.PartII.Chapter01.Entry_1_7_17.rightSeries]
      exact tsum_congr (fun n => congrFun hterm3 n)]
    change RNotes.PartII.Chapter01.Entry_1_7_17.phi a q *
        RNotes.PartII.Chapter01.Entry_1_7_17.phi b q =
      RNotes.PartII.Chapter01.Entry_1_7_17.rightSeries a b q
    exact RNotes.PartII.Chapter01.Entry_1_7_17.identity a b q hq
  exact ⟨hsum1, hsum2, hsum3, hval⟩
