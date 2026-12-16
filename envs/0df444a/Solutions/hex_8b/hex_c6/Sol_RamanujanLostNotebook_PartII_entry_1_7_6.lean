-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:31:30.737227+00:00
-- url     : https://prove2.me/submissions/27cd1a15-e847-4a99-9d2d-ad3a5212a31b

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_6`

Title: A general-theta and phi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.6, p. 32, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_6.identity`. `Entry_1_7_6.identity`: leftSeries q = q * ramanujanTheta (-q) (-q^7)/phiNeg q on ‖q‖<1.
Difference: phiNeg vs `thetaPhi (-q)` translation as in Entry 1.7.4.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) ∧
    (∑' n : ℕ, qPoch (-q) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) (n + 1))) =
      q * ramanujanTheta (-q) (-(q ^ 7)) / thetaPhi (-q) := by
  have hterm : (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1)))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_6.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_6.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    obtain ⟨E, hE⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
    have hbase0 : Summable (fun n : ℕ =>
        ‖q‖ ^ (RNotesQseries.triangular (n + 1))) := by
      simpa [norm_pow] using ((summable_nat_add_iff 1).2
        (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
          1 q (by norm_num) hq))
    have hbase : Summable (fun n : ℕ =>
        (C * (D * E)) * ‖q‖ ^ (RNotesQseries.triangular (n + 1))) :=
      hbase0.mul_left (C * (D * E))
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    have hr : 0 ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) := pow_nonneg (norm_nonneg q) _
    have h1 : ‖RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
        ‖q‖ ^ ((n + 1) * (n + 2) / 2) ≤
        C * ‖q‖ ^ ((n + 1) * (n + 2) / 2) := mul_le_mul_of_nonneg_right (hC n) hr
    have h2 : ‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
        ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ E * D :=
      mul_le_mul (hE (n + 1)) (hD n) (norm_nonneg _) hE0
    have h3 : (‖RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
        ‖q‖ ^ ((n + 1) * (n + 2) / 2)) *
        (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) ≤
        (C * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) * (E * D) :=
      mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC0 hr)
    have hexp : (n + 1) * (n + 2) / 2 = RNotesQseries.triangular (n + 1) := by
      unfold RNotesQseries.triangular
      congr 1
    calc
      ‖RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
          ‖q‖ ^ ((n + 1) * (n + 2) / 2) *
          (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)
          = (‖RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
              ‖q‖ ^ ((n + 1) * (n + 2) / 2)) *
              (‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
                ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) := by ring
      _ ≤ (C * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) * (E * D) := h3
      _ = (C * (D * E)) * ‖q‖ ^ (RNotesQseries.triangular (n + 1)) := by
            rw [hexp]
            ring
  have hval : (∑' n : ℕ, qPoch (-q) (q ^ 2) n * q ^ ((n + 1) * (n + 2) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) =
      q * ramanujanTheta (-q) (-(q ^ 7)) / thetaPhi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_6.leftSeries q =
      q * ramanujanTheta (-q) (-(q ^ 7)) / thetaPhi (-q)
    rw [RNotes.PartII.Chapter01.Entry_1_7_6.identity q hq]
    simp only [RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg, ← thetaPhi_eq_ramanujanTheta]
    rfl
  exact ⟨hsum, hval⟩
