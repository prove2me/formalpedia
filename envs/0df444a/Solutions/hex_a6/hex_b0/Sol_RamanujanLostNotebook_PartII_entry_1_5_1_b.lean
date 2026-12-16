-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:39.256472+00:00
-- url     : https://prove2.me/submissions/534edc6c-e581-4d7f-aa44-07fb81da07e6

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
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_5_1_b`

Title: Gaussian series with two product expansions — second equality.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.1, p. 23, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_5_1.regularLocusIdentity`. `Entry_1_5_1.regularLocusIdentity` under both admissibility families (node's hB and hC) gives both equalities; the node's second equality follows by chaining them (or from `relationToSource` with `correctedIdentity`).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote states both equalities in one conjunction; the node splits them.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (hB : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1)
    (hC : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) ∧
    qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) =
      qPochInf (-(a * q)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) := by
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have harg1 : (-(a * q ^ 2) : ℂ) = -a * q ^ 2 := by ring
  have harg2 : (-(a * q) : ℂ) = -a * q := by ring
  have hterm1 : (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralTerm
    rw [harg1]
  have hterm2 : (fun n : ℕ => a ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_1.secondLiteralTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_5_1.secondLiteralTerm
    rw [harg2]
  have hfirst : RNotes.PartII.Chapter01.Entry_1_5_1.FirstDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (-a * q ^ 2) * (q ^ 2) ^ k = -(a * q ^ (2 * k + 2)) := by
      rw [← pow_mul]
      ring
    rw [hmul] at h
    have h' : a * q ^ (2 * k + 2) = -1 := by
      linear_combination h
    exact hB k h'
  have hsecond : RNotes.PartII.Chapter01.Entry_1_5_1.SecondDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (-a * q) * (q ^ 2) ^ k = -(a * q ^ (2 * k + 1)) := by
      rw [← pow_mul]
      ring
    rw [hmul] at h
    have h' : a * q ^ (2 * k + 1) = -1 := by
      linear_combination h
    exact hC k h'
  have hfin1 : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (-(a * q ^ 2)) (q ^ 2) n ≠ 0 := by
    intro n
    rw [harg1]
    exact hfirst n
  have hfin2 : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) n ≠ 0 := by
    intro n
    rw [harg2]
    exact hsecond n
  have htri_le_sq (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_le_sq_add (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 + n := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have hsum1 : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-(a * q ^ 2)) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-(a * q ^ 2)) (q ^ 2) hq2 hfin1)
    let K : ℝ := ‖a‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hterm_le (n : ℕ) : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K]; linarith) n)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_sq n))
        (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) *
          (‖(RNotes.Upstream.finiteQPoch (-(a * q ^ 2)) (q ^ 2) n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hsum2 : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-(a * q)) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-(a * q)) (q ^ 2) hq2 hfin2)
    let K : ℝ := ‖a‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hterm_le (n : ℕ) : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2 + n) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K]; linarith) n)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_sq_add n))
        (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ (n ^ 2 + n) *
          (‖(RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖)
          ≤ (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_le n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hval : qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) =
      qPochInf (-(a * q)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) := by
    rw [hterm1, hterm2, harg1, harg2]
    change RNotes.qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        RNotes.PartII.Chapter01.Entry_1_5_1.firstLiteralSeries a q =
      RNotes.qPochhammerInfinity (-a * q) (q ^ 2) *
        RNotes.PartII.Chapter01.Entry_1_5_1.secondLiteralSeries a q
    exact (RNotes.PartII.Chapter01.Entry_1_5_1.regularLocusIdentity a q hq hfirst hsecond).2
  exact ⟨hsum1, hsum2, hval⟩
