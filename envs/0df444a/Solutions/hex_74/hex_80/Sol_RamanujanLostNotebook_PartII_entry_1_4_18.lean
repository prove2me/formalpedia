-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_18
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:52:52.493484+00:00
-- url     : https://prove2.me/submissions/fb8f8eca-e708-491e-8045-a54c5d07c698

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_ee.hex_df.Def_RNotes_PartII_Chapter01_Entry_1_4_18
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_18`

Title: Editorially completed mixed-base transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.18, p. 22, eq. (1.4.24).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_18.regularLocusIdentity`. `Entry_1_4_18.regularLocusIdentity` under `localDomain a b q` (‖q‖<1, b≠0, ‖-a/b‖<1) and the three admissibility families (a*q^2;q^2)_n, (-b*q;q)_(2n), (a*q;q)_n nonzero gives the node's three-factor quotient identity. All three follow from the node's ha (a*q^(j+1) ≠ 1) and hb' (b*q^(j+1) ≠ -1).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node's ‖a‖<‖b‖ equals rnote's ‖-a/b‖<1 for b ≠ 0 (norm_div).
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). No standalone summability lemmas.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hb : b ≠ 0) (hab : ‖a‖ < ‖b‖)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) (hb' : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ =>
      qPoch (-a / b) (q ^ 2) n * b ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) ∧
    Summable (fun n : ℕ =>
      qPoch (-b * q ^ 2) (q ^ 2) n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) *
        (-a / b) ^ n) ∧
    (∑' n : ℕ, qPoch (-a / b) (q ^ 2) n * b ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) =
      qPochInf (-b * q) q / qPochInf (a * q) q *
        (qPochInf (-a / b) (q ^ 2) * qPochInf (a * q) q / qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (-b * q ^ 2) (q ^ 2) n /
            (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) * (-a / b) ^ n)) := by
  have htermL : (fun n : ℕ => qPoch (-a / b) (q ^ 2) n * b ^ n *
      q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_18.leftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_18.leftTerm
    rw [RNotesQseries.triangular]
  have htermR : (fun n : ℕ => qPoch (-b * q ^ 2) (q ^ 2) n /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) * (-a / b) ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_18.rightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_18.rightTerm
    ring
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hloc : ‖-a / b‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one hbpos]
    exact hab
  have hlocal : RNotes.PartII.Chapter01.Entry_1_4_18.localDomain a b q :=
    ⟨⟨hq, hb⟩, hloc⟩
  have hleft : RNotes.PartII.Chapter01.Entry_1_4_18.LeftDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (a * q ^ 2) * (q ^ 2) ^ k = a * q ^ (2 * k + 2) := by
      rw [← pow_mul]
      ring
    rw [hmul] at h
    have h' : a * q ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      exact h.symm
    exact ha (2 * k + 1) h'
  have hmiddle : RNotes.PartII.Chapter01.Entry_1_4_18.MiddleDenominatorAdmissible a q := by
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
  have hright : RNotes.PartII.Chapter01.Entry_1_4_18.RightDenominatorAdmissible b q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have hmul : (-b * q) * q ^ k = -(b * q ^ (k + 1)) := by
      rw [pow_succ]
      ring
    rw [hmul] at h
    have h' : b * q ^ (k + 1) = -1 := by
      have := congrArg Neg.neg h
      simpa using this.symm
    exact hb' k h'
  have hsumL : Summable (fun n : ℕ => qPoch (-a / b) (q ^ 2) n * b ^ n *
      q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) := by
    rw [htermL]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a / b) (q ^ 2) hq2
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (a * q ^ 2) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q ^ 2) (q ^ 2) hq2 hleft)
    let K : ℝ := ‖b‖ + 1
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
    have hbase : Summable (fun n : ℕ => (C * D1 * D2) *
        (K ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_18.leftTerm
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hB0 : 0 ≤ ‖b‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have hKpow : ‖b‖ ^ n ≤ K ^ n :=
      pow_le_pow_left₀ (norm_nonneg b) (by dsimp [K]; linarith) n
    have hB : ‖b‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n ≤
        K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul hKpow le_rfl (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    have hinv : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ D1 * D2 :=
      mul_le_mul (hD1 n) (hD2 n) (norm_nonneg _) hD10
    have h1 : ‖RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) n‖ *
        (‖b‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hB hB0 hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) n‖ *
        (‖b‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) *
        (‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)⁻¹‖) ≤
        C * (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D1 * D2) :=
      mul_le_mul h1 hinv
        (mul_nonneg (norm_nonneg ((RNotes.Upstream.finiteQPoch q q n)⁻¹))
          (norm_nonneg ((RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)⁻¹)))
        (mul_nonneg hC0 (mul_nonneg (pow_nonneg hK n)
          (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n))))
    convert h2 using 1 <;> ring
  have hsumR : Summable (fun n : ℕ => qPoch (-b * q ^ 2) (q ^ 2) n /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) * (-a / b) ^ n) := by
    rw [htermR]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-b * q ^ 2) (q ^ 2) hq2
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    have hfinB : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-b * q) q n ≠ 0 := by
      intro n
      apply RNotes.finiteQPoch_ne_zero_of_factors
      intro k
      rw [RNotes.qPochhammerFactor]
      apply sub_ne_zero.mpr
      intro h
      have hmul : (-b * q) * q ^ k = -(b * q ^ (k + 1)) := by
        rw [pow_succ]
        ring
      rw [hmul] at h
      have h' : b * q ^ (k + 1) = -1 := by
        have := congrArg Neg.neg h
        simpa using this.symm
      exact hb' k h'
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-b * q) q hq
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-b * q) q hq hfinB)
    let K : ℝ := ‖-a / b‖
    have hK : 0 ≤ K := norm_nonneg _
    have hKlt : K < 1 := hloc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hD1 0)
    have hD20 : 0 ≤ D2 := (norm_nonneg _).trans (hD2 0)
    have hbase0 : Summable (fun n : ℕ => K ^ n) :=
      summable_geometric_of_lt_one hK hKlt
    have hbase : Summable (fun n : ℕ => (C * D1 * D2) * K ^ n) :=
      hbase0.mul_left (C * D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_18.rightTerm
    simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hinv : ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch (-b * q) q (2 * n))⁻¹‖ ≤ D1 * D2 :=
      mul_le_mul (hD1 n) (hD2 (2 * n)) (norm_nonneg _) hD10
    have h1 : ‖RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n‖ * K ^ n ≤
        C * K ^ n :=
      mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hK n)
    have h2 : ‖RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n‖ * K ^ n *
        (‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (-b * q) q (2 * n))⁻¹‖) ≤
        C * K ^ n * (D1 * D2) :=
      mul_le_mul h1 hinv
        (mul_nonneg (norm_nonneg ((RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹))
          (norm_nonneg ((RNotes.Upstream.finiteQPoch (-b * q) q (2 * n))⁻¹)))
        (mul_nonneg hC0 (pow_nonneg hK n))
    convert h2 using 1 <;> (simp [K, norm_div, mul_pow]; ring)
  have hval : (∑' n : ℕ, qPoch (-a / b) (q ^ 2) n * b ^ n *
        q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) =
      qPochInf (-b * q) q / qPochInf (a * q) q *
        (qPochInf (-a / b) (q ^ 2) * qPochInf (a * q) q / qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (-b * q ^ 2) (q ^ 2) n /
            (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) * (-a / b) ^ n)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_4_18.literalStatement a b q
    exact RNotes.PartII.Chapter01.Entry_1_4_18.regularLocusIdentity a b q hlocal hleft hright hmiddle
  exact ⟨hsumL, hsumR, hval⟩
