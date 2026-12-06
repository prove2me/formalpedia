-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:39.857526+00:00
-- url     : https://prove2.me/submissions/ed6a37bd-4191-4630-a895-208b24e2e646

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_9d.hex_39.Def_RNotes_PartI_Chapter11_Entry_11_2_1
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_1_d`

Title: Rogers–Ramanujan–Slater series identity (11.2.4).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.1, p. 252, eq. (11.2.4).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part04` (module `RNotes.PartI.Chapter11.Entry_11_2_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_1.part04` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.4); this node is part 04 of the four parts of Entry 11.2.1.
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n + 1) ≠ 0` and `qPochInf q (q ^ 2) ≠ 0`, absent from the rnote statement (they follow from `‖q‖ < 1`).
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n + 1) ≠ 0) ∧
    qPochInf q (q ^ 2) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2 + 2 * n) / qPoch q q (2 * n + 1))
      (rrH (q ^ 4) / qPochInf q (q ^ 2)) := by
  have hpoch (a r : ℂ) (n : ℕ) :
      qPoch a r n = RNotes.PartI.Chapter11.poch a r n := by
    rfl
  have hinf (a r : ℂ) :
      qPochInf a r = RNotes.qPochhammerInfinity a r := by
    rfl
  have hH (r : ℂ) : rrH r = RNotes.PartI.Chapter11.H r := by
    simp only [rrH, RNotes.PartI.Chapter11.H, hpoch]
  have hfinite (n : ℕ) :
      qPoch q q n = RNotes.Upstream.finiteQPoch q q n :=
    (hpoch q q n).trans (RNotes.finiteQPoch_eq_prod_range q q n).symm
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hP : qPochInf q (q ^ 2) ≠ 0 := by
    rw [hinf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq)
  have hmajor : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  have hs : Summable (fun n : ℕ =>
      q ^ (n ^ 2 + 2 * n) / qPoch q q (2 * n + 1)) := by
    refine hmajor.of_norm_bounded ?_
    intro n
    have hn : n ≤ n ^ 2 + 2 * n := by omega
    rw [hfinite, div_eq_mul_inv, norm_mul, norm_pow]
    exact mul_le_mul
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn)
      (hC (2 * n + 1)) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
  have hr :
      (∑' n : ℕ, (q ^ (n ^ 2 + 2 * n) /
        RNotes.PartI.Chapter11.poch q q (2 * n + 1))) =
        RNotes.PartI.Chapter11.H (q ^ 4) /
          RNotes.qPochhammerInfinity q (q ^ 2) :=
    RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part04 q hq
  have he :
      (∑' n : ℕ, (q ^ (n ^ 2 + 2 * n) / qPoch q q (2 * n + 1))) =
        rrH (q ^ 4) / qPochInf q (q ^ 2) := by
    simpa only [hpoch, hinf, hH] using hr
  refine ⟨?_, hP, ?_⟩
  · intro n
    rw [hfinite]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n + 1)
  · rw [← he]
    exact hs.hasSum
