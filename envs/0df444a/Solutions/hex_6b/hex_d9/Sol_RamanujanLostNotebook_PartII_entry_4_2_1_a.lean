-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:26.654569+00:00
-- url     : https://prove2.me/submissions/ca225a03-a366-40c6-b7d6-33f1e094e538

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_1_a`

Title: First Rogers parameter identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.1, p. 83, eq. (4.2.1), first equality.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_1.first_identity`. rnote proves (aq;q)_inf * sum a^n q^(n^2)/(q;q)_n = middleSeries a q for every complex a and ‖q‖<1, where middleSeries is the sum over n>=0 of the printed Rogers terms with the n=0 coefficient replaced by 1 (polynomial continuation, only differs from the literal quotient at a=1). Summability of the left series is `RNotes.PartII.Chapter04.Entry_4_2_1.leftTerm_summable` (Entry_4_2_1_Limit) and of
the middle series `middleTerm_summable` (Entry_4_2_1). The node's HasSum over the shifted index n+1 follows by peeling off the n=0 term (equal to 1) with `Summable.sum_add_tsum_nat_add`; the term at index n+1 is the same expression with exponent 2(n+1)^2+C(n+1,2) = (n+1)(5(n+1)-1)/2 (rnote uses the choose form, the node the division form; the product is even so they agree). The full theorem `Entry_4_2_1.identity` (statement a q) bundles this with the second equality.
Difference: rnote states the full series (index from 0, constant term 1) while the node states the tail from n+1 with the constant 1 moved to the right side as -1; needs summability + one-term split.
Difference: rnote exponent is 2n^2 + Nat.choose n 2; node uses n*(5n-1)/2 with natural division (equal since n(5n-1) is even).
Difference: rnote uses qPochhammerInfinity and Upstream.finiteQPoch; node uses qPochInf and qPoch (same products, only notation).
Difference: node's Summable conjunct is rnote's leftTerm_summable; the node writes the denominator qPoch q q n, rnote Upstream.finiteQPoch q q n.
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1))
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2) / qPoch q q n) + (-1)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ), qPoch x y m = RNotesQseries.qPoch x y m := by
    intro x y m
    rw [hqPoch_prod]
    rfl
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.leftTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_1.leftTerm_summable a q hq
  have hmiddle : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm_summable a q hq
  have hid := RNotes.PartII.Chapter04.Entry_4_2_1.first_identity a q hq
  have hmiddleTail : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q (n + 1)) :=
    (summable_nat_add_iff 1).2 hmiddle
  have htail : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q (n + 1))
      (RNotes.PartII.Chapter04.Entry_4_2_1.middleSeries a q - 1) := by
    have hsplit := hmiddle.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    have h0 : RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm a q 0 = 1 := by
      rw [RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm_zero]
      simp [RNotes.PartII.Chapter04.Entry_4_2_1.baseTerm]
    convert hmiddleTail.hasSum using 1
    simp only [RNotes.PartII.Chapter04.Entry_4_2_1.middleSeries]
    rw [hsplit.symm, h0]
    ring
  refine ⟨?_, ?_⟩
  · convert hleft using 1
    funext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_1.leftTerm, hqPoch_eq,
      RNotes.Upstream.finiteQPoch]
  · convert htail using 1
    · funext n
      rw [show (n + 1) - 1 = n by omega]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_1.middleTerm,
        RNotes.PartII.Chapter04.Entry_4_2_1.regularizedAlphaCore,
        hqPoch_eq, RNotes.Upstream.finiteQPoch]
      have hexp : 2 * (n + 1) ^ 2 + (n + 1).choose 2 =
          (n + 1) * (5 * (n + 1) - 1) / 2 :=
        RNotes.PartII.Chapter04.Entry_4_2_1.sourceMiddleExponent_eq_printed (n + 1)
      rw [hexp]
      ring
    · rw [← hid]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_1.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_2_1.leftTerm, qPochInf,
        RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
        hqPoch_eq, RNotes.Upstream.finiteQPoch]
      ring
