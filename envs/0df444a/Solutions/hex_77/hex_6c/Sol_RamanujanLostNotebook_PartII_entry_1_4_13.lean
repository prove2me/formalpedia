-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:19.429623+00:00
-- url     : https://prove2.me/submissions/b83ced3b-cb9e-4a27-b0f9-369e1d9c25e1

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_2d.hex_a1.Def_RNotes_PartII_Chapter01_Entry_1_4_13
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_13`

Title: Even and odd reciprocal-product decomposition.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.13, p. 20, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_13.regularLocusIdentity`. `Entry_1_4_13.regularLocusIdentity` under `sourceDomain a q` (‖q‖<1, ‖a‖<1) and `DenominatorAdmissible b q` ((b*q;q)_m ≠ 0, equal to the node's hb) states the literal quotient formula of the node.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Entry_1_4_13.lean only proves summability of the double series, not of the three printed series individually.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => (a * q) ^ n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q) (q ^ 2) n * b ^ (2 * n) * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) * q ^ (2 * n ^ 2 + 3 * n + 1) /
        qPoch q q (2 * n + 1)) ∧
    (∑' n : ℕ, (a * q) ^ n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) =
      1 / (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * b ^ (2 * n) * q ^ (2 * n ^ 2 + n) /
            qPoch q q (2 * n)) -
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) * q ^ (2 * n ^ 2 + 3 * n + 1) /
            qPoch q q (2 * n + 1)) := by
  have htermL : (fun n : ℕ => (a * q) ^ n /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_13.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.leftTerm
    rfl
  have htermF : (fun n : ℕ => qPoch (a * q) (q ^ 2) n * b ^ (2 * n) *
      q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_13.firstRightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.firstRightTerm
    rfl
  have htermS : (fun n : ℕ => qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) *
      q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_13.secondRightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.secondRightTerm
    rfl
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_13.sourceDomain a q := ⟨hq, ha⟩
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have haqn : ‖a * q‖ < 1 :=
    RNotes.PartII.Chapter01.Entry_1_4_13.norm_aq_lt_one a q hsource
  have hden : RNotes.PartII.Chapter01.Entry_1_4_13.DenominatorAdmissible b q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (b * q) * q ^ k = b * q ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [hmul] at h
    exact hb k h.symm
  have htri_le_first (n : ℕ) : RNotesQseries.triangular n ≤ 2 * n ^ 2 + n := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_le_second (n : ℕ) : RNotesQseries.triangular n ≤ 2 * n ^ 2 + 3 * n + 1 := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have hsumL : Summable (fun n : ℕ => (a * q) ^ n /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) := by
    rw [htermL]
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (b * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hden)
    have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hD1 0)
    have hD20 : 0 ≤ D2 := (norm_nonneg _).trans (hD2 0)
    have hbase0 : Summable (fun n : ℕ => ‖a * q‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg _) haqn
    have hbase : Summable (fun n : ℕ => (D1 * D2) * ‖a * q‖ ^ n) :=
      hbase0.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.leftTerm
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hinv : ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch (b * q) q n)⁻¹‖ ≤ D1 * D2 :=
      mul_le_mul (hD1 n) (hD2 n) (norm_nonneg _) hD10
    calc
      (‖a‖ * ‖q‖) ^ n *
          (‖(RNotes.Upstream.finiteQPoch (b * q) q n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖)
          = ‖a * q‖ ^ n *
            (‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
              ‖(RNotes.Upstream.finiteQPoch (b * q) q n)⁻¹‖) := by
            rw [norm_mul, mul_pow]
            ring
      _ ≤ ‖a * q‖ ^ n * (D1 * D2) :=
            mul_le_mul_of_nonneg_left hinv (pow_nonneg (norm_nonneg _) _)
      _ = (D1 * D2) * (‖a‖ * ‖q‖) ^ n := by
        rw [norm_mul, mul_pow]
        ring
  have hsumF : Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * b ^ (2 * n) *
      q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) := by
    rw [htermF]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    let K : ℝ := ‖b‖ ^ 2 + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) *
        (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.firstRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hbpow : ‖b‖ ^ (2 * n) ≤ K ^ n := by
      have h := pow_le_pow_left₀ (pow_nonneg (norm_nonneg b) 2)
        (by change ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 + 1; linarith) n
      simpa [pow_mul] using h
    have hqpow : ‖q‖ ^ (2 * n ^ 2 + n) ≤
        ‖q‖ ^ RNotesQseries.triangular n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_first n)
    have hB : ‖b‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul hbpow hqpow (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hB0 : 0 ≤ ‖b‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
        (‖b‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n)) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hB hB0 hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
        (‖b‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2 + n)) *
        ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD (2 * n)) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (pow_nonneg hK n)
          (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n))))
    convert h2 using 1 <;> ring
  have hsumS : Summable (fun n : ℕ => qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) *
      q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1)) := by
    rw [htermS]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q ^ 2) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    let K : ℝ := ‖b‖ ^ 2 + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hb1 : 0 ≤ ‖b‖ + 1 := by positivity
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D * (‖b‖ + 1)) *
        (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D * (‖b‖ + 1))
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_13.secondRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hbpow : ‖b‖ ^ (2 * n + 1) ≤ (‖b‖ + 1) * K ^ n := by
      have h := pow_le_pow_left₀ (pow_nonneg (norm_nonneg b) 2)
        (by change ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 + 1; linarith) n
      have h2 : (‖b‖ ^ 2) ^ n ≤ K ^ n := by simpa [pow_mul] using h
      have hb0 : ‖b‖ ≤ ‖b‖ + 1 := by linarith [norm_nonneg b]
      calc
        ‖b‖ ^ (2 * n + 1) = ‖b‖ * (‖b‖ ^ 2) ^ n := by
          rw [pow_succ, pow_mul]
          ring
        _ ≤ (‖b‖ + 1) * K ^ n :=
          mul_le_mul hb0 h2 (pow_nonneg (pow_nonneg (norm_nonneg b) 2) n) hb1
    have hqpow : ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) ≤
        ‖q‖ ^ RNotesQseries.triangular n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_second n)
    have hB : ‖b‖ ^ (2 * n + 1) * ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) ≤
        ((‖b‖ + 1) * K ^ n) * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul hbpow hqpow (pow_nonneg (norm_nonneg q) _)
        (mul_nonneg hb1 (pow_nonneg hK n))
    have hB0 : 0 ≤ ‖b‖ ^ (2 * n + 1) * ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n‖ *
        (‖b‖ ^ (2 * n + 1) * ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1)) ≤
        C * (((‖b‖ + 1) * K ^ n) * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hB hB0 hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n‖ *
        (‖b‖ ^ (2 * n + 1) * ‖q‖ ^ (2 * n ^ 2 + 3 * n + 1)) *
        ‖(RNotes.Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖ ≤
        C * (((‖b‖ + 1) * K ^ n) * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD (2 * n + 1)) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (mul_nonneg hb1 (pow_nonneg hK n))
          (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n))))
    convert h2 using 1 <;> ring
  have hval : (∑' n : ℕ, (a * q) ^ n /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) =
      1 / (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * b ^ (2 * n) * q ^ (2 * n ^ 2 + n) /
            qPoch q q (2 * n)) -
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) *
            q ^ (2 * n ^ 2 + 3 * n + 1) / qPoch q q (2 * n + 1)) := by
    rw [htermL, htermF, htermS]
    change RNotes.PartII.Chapter01.Entry_1_4_13.leftSeries a b q =
      (1 : ℂ) /
        (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) *
          RNotes.PartII.Chapter01.Entry_1_4_13.firstRightSeries a b q -
        (1 : ℂ) / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          RNotes.PartII.Chapter01.Entry_1_4_13.secondRightSeries a b q
    rw [show (1 : ℂ) / (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) *
          RNotes.PartII.Chapter01.Entry_1_4_13.firstRightSeries a b q =
        RNotes.PartII.Chapter01.Entry_1_4_13.firstRightSeries a b q /
          (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) by ring,
      show (1 : ℂ) / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          RNotes.PartII.Chapter01.Entry_1_4_13.secondRightSeries a b q =
        RNotes.PartII.Chapter01.Entry_1_4_13.secondRightSeries a b q /
          (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) by ring]
    change RNotes.PartII.Chapter01.Entry_1_4_13.statement a b q
    exact RNotes.PartII.Chapter01.Entry_1_4_13.regularLocusIdentity a b q hsource hden
  exact ⟨hsumL, hsumF, hsumS, hval⟩
