-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:11.483573+00:00
-- url     : https://prove2.me/submissions/194debb7-555e-424a-bb26-caf121829add

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_3`

Title: Quadratic parameter and base-change transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.3, p. 30, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_3.regularLocusIdentity`. `Entry_1_7_3.regularLocusIdentity` under ‖q‖<1 and `LiteralAdmissible a c q` (a≠0, c≠0, (a*q;q)_n ≠ 0, (c*q;q^2)_n ≠ 0 — exactly the node's hypotheses) states the node's identity.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). `leftKernel_summable`/`rightKernel_summable` are for internal kernels.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a c q : ℂ) (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) (hc : ∀ j : ℕ, c * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) ∧
    (∑' n : ℕ, qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q) q n)) =
      qPochInf (c * q) (q ^ 2) / qPochInf (a * q) q *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) := by
  have htermL : (fun n : ℕ => qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_3.literalLeftTerm a c q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.literalLeftTerm
    rw [RNotesQseries.triangular]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n *
      q ^ (n ^ 2 + n) / (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_3.literalRightTerm a c q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.literalRightTerm
    rfl
  have hdenL : RNotes.PartII.Chapter01.Entry_1_7_3.LeftDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (a * q) * q ^ k = a * q ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [hmul] at h
    exact ha k h.symm
  have hdenR : RNotes.PartII.Chapter01.Entry_1_7_3.RightDenominatorAdmissible c q := by
    intro n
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
  have hadm : RNotes.PartII.Chapter01.Entry_1_7_3.LiteralAdmissible a c q :=
    ⟨ha0, hc0, hdenL, hdenR⟩
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have htri_le_sq_add (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 + n := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have hsumL : Summable (fun n : ℕ => qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q) q n)) := by
    rw [htermL]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (c / a) q hq
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (a * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq hdenL)
    let K : ℝ := ‖a‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hD1 0)
    have hD20 : 0 ≤ D2 := (norm_nonneg _).trans (hD2 0)
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ =>
        (C * D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.literalLeftTerm
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hB0 : 0 ≤ ‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have hKpow : ‖a‖ ^ n ≤ K ^ n :=
      pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K]; linarith) n
    have hB : ‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul hKpow le_rfl (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hinv : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹‖ ≤ D1 * D2 :=
      mul_le_mul (hD1 n) (hD2 n) (norm_nonneg _) hD10
    have h1 : ‖RNotes.Upstream.finiteQPoch (c / a) q n‖ *
        (‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hB hB0 hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (c / a) q n‖ *
        (‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) *
        (‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹‖) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D1 * D2) :=
      mul_le_mul h1 hinv
        (mul_nonneg (norm_nonneg ((RNotes.Upstream.finiteQPoch q q n)⁻¹))
          (norm_nonneg ((RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹)))
        (mul_nonneg hC0 (mul_nonneg (pow_nonneg hK n)
          (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n))))
    convert h2 using 1 <;> ring
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n *
      c ^ n * q ^ (n ^ 2 + n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) := by
    rw [htermR]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a ^ 2 * q / c) (q ^ 2) hq2
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (c * q) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (c * q) (q ^ 2) hq2 hdenR)
    let K : ℝ := ‖c‖ + 1
    have hK : 0 ≤ K := by
      dsimp [K]
      positivity
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hD1 0)
    have hD20 : 0 ≤ D2 := (norm_nonneg _).trans (hD2 0)
    have hbase0 : Summable (fun n : ℕ =>
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K q hK hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ =>
        (C * D1 * D2) * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.literalRightTerm
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    have hB0 : 0 ≤ ‖c‖ ^ n * ‖q‖ ^ (n ^ 2 + n) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have hKpow : ‖c‖ ^ n ≤ K ^ n :=
      pow_le_pow_left₀ (norm_nonneg c) (by dsimp [K]; linarith) n
    have hqpow : ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ RNotesQseries.triangular n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_sq_add n)
    have hB : ‖c‖ ^ n * ‖q‖ ^ (n ^ 2 + n) ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul hKpow hqpow (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hinv : ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) n)⁻¹‖ ≤ D1 * D2 :=
      mul_le_mul (hD1 n) (hD2 n) (norm_nonneg _) hD10
    have h1 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q / c) (q ^ 2) n‖ *
        (‖c‖ ^ n * ‖q‖ ^ (n ^ 2 + n)) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hB hB0 hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q / c) (q ^ 2) n‖ *
        (‖c‖ ^ n * ‖q‖ ^ (n ^ 2 + n)) *
        (‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) n)⁻¹‖) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D1 * D2) :=
      mul_le_mul h1 hinv
        (mul_nonneg (norm_nonneg ((RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹))
          (norm_nonneg ((RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) n)⁻¹)))
        (mul_nonneg hC0 (mul_nonneg (pow_nonneg hK n)
          (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n))))
    convert h2 using 1 <;> ring
  have hval : (∑' n : ℕ, qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q) q n)) =
      qPochInf (c * q) (q ^ 2) / qPochInf (a * q) q *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_7_3.literalStatement a c q
    exact RNotes.PartII.Chapter01.Entry_1_7_3.regularLocusIdentity a c q hq hadm
  exact ⟨hsumL, hsumR, hval⟩
