-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:17.04039+00:00
-- url     : https://prove2.me/submissions/30ca55c0-5337-44cf-86f3-7a192386a4aa

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_1f.hex_2a.Def_RNotes_PartII_Chapter01_Entry_1_7_4
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_4`

Title: A phi quotient from a triangular series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.4, p. 31, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_4.identity`. `Entry_1_7_4.identity`: leftSeries q = phiNeg(q^4)/phiNeg(q) on ‖q‖<1, with phiNeg z = ramanujanTheta (-z) (-z).
Difference: Node uses `thetaPhi (-(q^4))`, `thetaPhi (-q)`; rnote uses `ramanujanTheta (-z) (-z)`; need thetaPhi z = ramanujanTheta z z (termwise exponent identity natAbs n ^ 2 = toNat(n(n+1)/2)+toNat(n(n-1)/2)), not proved for Part II in rnote.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) ∧
    (∑' n : ℕ, qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) n)) =
      thetaPhi (-(q ^ 4)) / thetaPhi (-q) := by
  have hterm : (fun n : ℕ => qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_4.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_4.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (fun n : ℕ => qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-1) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨E, hE⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
    have hbase : Summable (fun n : ℕ => (C * (D * E)) * ‖q‖ ^ (n * (n + 1) / 2)) := by
      simpa [RNotesQseries.triangular] using
        (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
          1 q (by norm_num) hq).mul_left (C * (D * E))
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hr : 0 ≤ ‖q‖ ^ (n * (n + 1) / 2) := pow_nonneg (norm_nonneg q) _
    have h1 : ‖RNotes.Upstream.finiteQPoch (-1) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1) / 2) ≤
        C * ‖q‖ ^ (n * (n + 1) / 2) := mul_le_mul_of_nonneg_right (hC n) hr
    have h2 : ‖(RNotes.Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ E * D :=
      mul_le_mul (hE n) (hD n) (norm_nonneg _) hE0
    have h3 : (‖RNotes.Upstream.finiteQPoch (-1) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1) / 2)) *
        (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) ≤
        (C * ‖q‖ ^ (n * (n + 1) / 2)) * (E * D) :=
      mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC0 hr)
    calc
      ‖RNotes.Upstream.finiteQPoch (-1) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1) / 2) *
          (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)
          = (‖RNotes.Upstream.finiteQPoch (-1) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1) / 2)) *
              (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖ *
                ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) := by ring
      _ ≤ (C * ‖q‖ ^ (n * (n + 1) / 2)) * (E * D) := h3
      _ = (C * (D * E)) * ‖q‖ ^ (n * (n + 1) / 2) := by ring
  have hval : (∑' n : ℕ, qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) =
      thetaPhi (-(q ^ 4)) / thetaPhi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_4.leftSeries q =
      thetaPhi (-(q ^ 4)) / thetaPhi (-q)
    rw [RNotes.PartII.Chapter01.Entry_1_7_4.identity q hq]
    simp only [RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg,
      ← thetaPhi_eq_ramanujanTheta]
  exact ⟨hsum, hval⟩
