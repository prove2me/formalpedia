-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:27.100185+00:00
-- url     : https://prove2.me/submissions/c50c89be-157f-413a-9680-9b9a2df1413e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_1e.hex_80.Def_RNotes_PartII_Chapter01_Entry_1_5_1
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_5_1_a`

Title: Gaussian series with two product expansions — first equality.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.1, p. 23, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_5_1.regularLocusIdentity`. The first equality is the first conjunct of `Entry_1_5_1.correctedIdentity` (leftSeries = extendedFirstSeries, no admissibility needed) combined with `Entry_1_5_1.firstProduct_mul_literalSeries` (which needs only `FirstDenominatorAdmissible a q`, equal to the node's hB). rnote's packaged `regularLocusIdentity` also requires the second admissibility family (node's hC), which the node does not
assume, so one should use the two lemmas, not the packaged theorem.
Difference: The packaged rnote theorem needs both denominator families; node a only the first. The needed pieces are separate rnote theorems, so no new mathematics is required.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Entry_1_5_1.lean has `squareTerm_summable` and `doubleTerm_summable` only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (hB : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) / qPoch q q n) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) ∧
    (∑' n : ℕ, a ^ n * q ^ (n ^ 2) / qPoch q q n) =
      qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) := by
  have harg : (-(a * q ^ 2) : ℂ) = -a * q ^ 2 := by ring
  have htermL : (fun n : ℕ => a ^ n * q ^ (n ^ 2) / qPoch q q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_1.leftTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_5_1.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have htermR : (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralTerm
    simp only [qPoch_eq_finiteQPoch]
    rw [harg]
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hden : RNotes.PartII.Chapter01.Entry_1_5_1.FirstDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (2 * k + 2) = -1 := by
      have hmul : a * q ^ (2 * k + 2) = -((-a * q ^ 2) * (q ^ 2) ^ k) := by
        rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [pow_mul]]
        rw [pow_add]
        ring
      rw [hmul, h]
    exact hB k h'
  let K : ℝ := max 1 ‖a‖
  have hK : 0 ≤ K := le_trans (norm_nonneg a) (le_max_right _ _)
  have hbase0 : Summable (fun n : ℕ =>
      K ^ n * ‖q ^ RNotesQseries.triangular n‖) :=
    RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq
  have htri_le (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
    have h2 : 2 * RNotesQseries.triangular n ≤ 2 * n ^ 2 := by
      rw [RNotesQseries.two_mul_triangular]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hterm_le (n : ℕ) : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
      K ^ n * ‖q‖ ^ (RNotesQseries.triangular n) := by
    have h1 : ‖a‖ ^ n ≤ K ^ n :=
      pow_le_pow_left₀ (norm_nonneg a) (le_max_right _ _) n
    have h2 : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ (RNotesQseries.triangular n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le n)
    exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
  have hsumL : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) / qPoch q q n) := by
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hbase : Summable (fun n : ℕ =>
        D * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) := hbase0.mul_left D
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ n ^ 2 * ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
            mul_le_mul (hterm_le n) (hD n) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = D * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hsumR : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-a * q ^ 2) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q ^ 2) (q ^ 2) hq2 hden)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch]
    rw [harg]
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ n ^ 2 *
          (‖(RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hval : (∑' n : ℕ, a ^ n * q ^ (n ^ 2) / qPoch q q n) =
      qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_5_1.leftSeries a q =
      qPochInf (-(a * q ^ 2)) (q ^ 2) *
        RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralSeries a q
    have hinf : qPochInf (-(a * q ^ 2)) (q ^ 2) =
        RNotes.qPochhammerInfinity (-(a * q ^ 2)) (q ^ 2) := rfl
    rw [hinf, harg]
    rw [(RNotes.PartII.Chapter01.Entry_1_5_1.correctedIdentity a q hq).1]
    rw [RNotes.PartII.Chapter01.Entry_1_5_1.firstProduct_mul_literalSeries a q hq hden]
  exact ⟨hsumL, hsumR, hval⟩
