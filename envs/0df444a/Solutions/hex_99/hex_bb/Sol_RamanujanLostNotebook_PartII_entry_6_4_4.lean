-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:33:15.183264+00:00
-- url     : https://prove2.me/submissions/2475ef1b-8f0e-4b6c-9e61-0944253d2a49

import Definitions.hex_4e.hex_6a.Def_RamanujanLostNotebook_PartII_ch06_ch06PartialTheta
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_fc.hex_82.Def_RNotes_PartII_Chapter06_Entry_6_4_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_4_4`

Title: Corrected residue-one minus residue-two expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.4.4, p. 131.
Follows from: `RNotes.PartII.Chapter06.Entry_6_4_4.regularLocusIdentity`. The node is the corrected version of the book's Entry 6.4.4: its left exponent is (n+1)(3n+2)/2, whereas the book prints (n+1)(3n+1)/2 (which rnote shows to be a statement/proof mismatch and keeps only as a non-asserted `literalStatement`). rnote proves the corrected identity `correctedLiteralStatement` on the regular locus: sum (-1)^n a^(2n+1) q^((n+1)(3n+2)/2)/(-aq^2;q^3)_(n+1) = (1/2) sum
a^(3n) q^(3n(3n+1)/2)(1 - a^2 q^(6n+3)) - (1/2)(psi(a,q) - 3 a q psi(a^3,q^9)), with the pole-safe `correctedIdentity` for all a. Summability lemmas: correctedLeftTerm_summable, correctedRightTerm_summable.
Difference: rnote's theorem takes an extra argument r with r^2 = q (used only to state the printed, uncorrected display); any complex square root works, so this is harmless.
Difference: rnote writes the corrected exponent as correctedExponent n, equal to (n+1)(3n+2)/2 by correctedExponent_eq_sourceRoute, matching the node's natural-number division.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node's hden1 is for all prefixes; rnote's LiteralAdmissible only for lengths n+1.
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06
open RNotes.PartII.Chapter06.Entry_6_4_4

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma ch06PartialTheta_eq_psi (a q : ℂ) :
    ch06PartialTheta a q = RNotes.PartII.Chapter06.Entry_6_4_1.psi a q := by
  simp only [ch06PartialTheta, RNotes.PartII.Chapter06.Entry_6_4_1.psi,
    RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm]

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  rw [Complex.sqrt]
  rw [← Complex.cpow_mul_nat]
  norm_num

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06
open RNotes.PartII.Chapter06.Entry_6_4_4
theorem solution (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 3) k ≠ 0) :
    (Summable (fun n : ℕ => (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1))))) ∧
    (Summable (fun n : ℕ => (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3))))))) ∧
    (Summable (fun k : ℕ => a ^ k * q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => (a ^ 3) ^ k * (q ^ 9) ^ (k * (k + 1) / 2))) ∧
    ((∑' n : ℕ, (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)))) = (((∑' n : ℕ, (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3)))))) / 2) - (((ch06PartialTheta a q) - (((3 * a) * q) * (ch06PartialTheta (a ^ 3) (q ^ 9)))) / 2))) := by
  have hq9 : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hreg : LiteralAdmissible a q := by
    intro n
    have h := hden1 (n + 1)
    rw [qPoch_eq_finite] at h
    simpa using h
  have h1 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_4.correctedLeftTerm_summable a q hq hreg
    apply h.congr
    intro n
    unfold RNotes.PartII.Chapter06.Entry_6_4_4.correctedLeftTerm
    rw [RNotes.PartII.Chapter06.Entry_6_4_4.correctedExponent_eq_sourceRoute]
    simp only [qPoch_eq_finite]
  have h2 : Summable (fun n : ℕ =>
      (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_3.rightMainTerm_summable a q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_4_3.rightMainTerm]
  have h3 : Summable (fun k : ℕ => a ^ k * q ^ (k * (k + 1) / 2)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable a q hq
    apply h.congr
    intro k
    simp only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm]
  have h4 : Summable (fun k : ℕ => (a ^ 3) ^ k * (q ^ 9) ^ (k * (k + 1) / 2)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable (a ^ 3) (q ^ 9) hq9
    apply h.congr
    intro k
    simp only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm]
  have h5 : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n + 1) *
        q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) =
      ((∑' n : ℕ, (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) / 2) -
        ((ch06PartialTheta a q - (3 * a) * q * ch06PartialTheta (a ^ 3) (q ^ 9)) / 2) := by
    have hp := RNotes.PartII.Chapter06.Entry_6_4_4.regularLocusIdentity a q
      (Complex.sqrt q) hq (complex_sqrt_sq q) hreg
    unfold RNotes.PartII.Chapter06.Entry_6_4_4.correctedLiteralStatement at hp
    have hleft : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ (2 * n + 1) *
        q ^ ((n + 1) * (3 * n + 2) / 2)) /
        qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)) =
        RNotes.PartII.Chapter06.Entry_6_4_4.correctedLeftSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_4_4.correctedLeftSeries
      apply tsum_congr
      intro n
      unfold RNotes.PartII.Chapter06.Entry_6_4_4.correctedLeftTerm
      rw [RNotes.PartII.Chapter06.Entry_6_4_4.correctedExponent_eq_sourceRoute]
      simp only [qPoch_eq_finite]
    have hright : (∑' n : ℕ, (a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
        (1 - a ^ 2 * q ^ (6 * n + 3)))) =
        RNotes.PartII.Chapter06.Entry_6_4_4.rightMainSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_4_4.rightMainSeries
      apply tsum_congr
      intro n
      rfl
    rw [hleft, hright, ch06PartialTheta_eq_psi, ch06PartialTheta_eq_psi]
    rw [hp]
    ring
  exact ⟨h1, h2, h3, h4, h5⟩
