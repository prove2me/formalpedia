-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:13.989885+00:00
-- url     : https://prove2.me/submissions/15b975fc-4ab2-4ef1-b3ce-0680797f0c05

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_9`

Title: Theta-weighted quadratic series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.9, p. 18, eq. (1.4.14).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_9.identity`. `Entry_1_4_9.identity`: phiNeg(q) * leftSeries q = rightSeries q, with phiNeg q = ramanujanTheta (-q) (-q) (rnote's f(-q,-q)); summability `leftSeries_summable`, `rightSeries_summable`; Ramanujan theta series summable by `RNotes.thetaSummable_of_norm_mul_lt_one`.
Difference: Node's extra conjunct Summable over Z of (-q)^(natAbs n ^ 2) follows from the theta summability lemma plus the same exponent identity.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-q) ^ (n.natAbs ^ 2)) ∧
    Summable (fun n : ℕ => q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    thetaPhi (-q) * (∑' n : ℕ, q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
  have htermL : (fun n : ℕ => q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_9.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_9.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_9.rightTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_9.rightTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hsum_sq : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) := by
    have hmax : Summable (fun n : ℕ => max 1 ‖q‖ * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (max 1 ‖q‖)
    refine Summable.of_nonneg_of_le ?_ ?_ hmax
    · intro n
      positivity
    · intro n
      have hn_sq : n ≤ n ^ 2 := by nlinarith
      calc
        ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n := pow_le_pow_of_le_one (norm_nonneg q) hq.le hn_sq
        _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := by
              have hmax1 : (1 : ℝ) ≤ max 1 ‖q‖ := le_max_left _ _
              have hp : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
              calc
                ‖q‖ ^ n = 1 * ‖q‖ ^ n := by ring
                _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := mul_le_mul_of_nonneg_right hmax1 hp
  have hsumZ : Summable (fun n : ℤ => (-q) ^ (n.natAbs ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hsum_sq.of_norm_bounded ?_
      intro n
      simp [norm_pow]
    · refine hsum_sq.of_norm_bounded ?_
      intro n
      simp [norm_pow]
  have hsumL : Summable (fun n : ℕ => q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_4_9.leftSeries_summable q hq
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_4_9.rightSeries_summable q hq
  have hval : thetaPhi (-q) *
      (∑' n : ℕ, q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL, htermR]
    rw [thetaPhi_eq_ramanujanTheta]
    change RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q *
      RNotes.PartII.Chapter01.Entry_1_4_9.leftSeries q =
      RNotes.PartII.Chapter01.Entry_1_4_9.rightSeries q
    rw [RNotes.PartII.Chapter01.Entry_1_4_9.identity q hq]
  exact ⟨hsumZ, hsumL, hsumR, hval⟩
