-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:29.412122+00:00
-- url     : https://prove2.me/submissions/1f6affe9-3b2b-4df7-ba75-396f278d3e40

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_59.hex_87.Def_RNotes_PartII_Chapter02_Entry_2_3_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_3_3`

Title: A q-hypergeometric expression for psi over phi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.3, p. 48.
Follows from: `RNotes.PartII.Chapter02.Entry_2_3_3.identity`. rnote proves leftSeries q = psi(q^2) / phiNeg q on norm q < 1, with leftTerm_summable and sourceDenominators.
Difference: psi and phi are rnote's versions of thetaPsi and thetaPhi (same series).
Difference: Theta summability conjuncts come from Foundation lemmas.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (q ^ 2) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => (qPoch (-q) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) (thetaPsi (q ^ 2) / thetaPhi (-q)) := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_3_3.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q, hq]
  -- Summability of the psi series.
  have hsum1 : Summable (fun k : ℕ => (q ^ 2) ^ (k * (k + 1) / 2)) := by
    have h := RNotes.summable_thetaNatTerm 1 (q ^ 2) hq2
    have h' : Summable (fun n : ℕ => RNotes.thetaNatTerm 1 (q ^ 2) (n + 1)) :=
      h.comp_injective (fun a b hab => Nat.succ.inj hab)
    refine h'.congr ?_
    intro n
    unfold RNotes.thetaNatTerm
    simp only [one_pow, one_mul]
    congr 1
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    ring
  -- The bilateral theta exponent identity: forward + backward = |n|^2.
  have hFB : ∀ n : ℤ,
      RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n = n.natAbs ^ 2 := by
    intro n
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
    have hF : 2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
      unfold RNotes.thetaForwardInteger
      rw [mul_comm]
      exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
    have hB : 2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
      unfold RNotes.thetaBackwardInteger
      rw [mul_comm]
      have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
        convert Int.two_dvd_mul_add_one (n - 1) using 1
        ring
      exact Int.ediv_mul_cancel hdiv
    have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow, pow_two, ← Nat.cast_mul, Int.natAbs_mul_self, pow_two]
    rw [hn]
    nlinarith [hF, hB]
  have hterm2 : ∀ n : ℤ,
      RNotes.ramanujanThetaTerm (-q) (-q) n = (-q) ^ (n.natAbs ^ 2) := by
    intro n
    rw [RNotes.ramanujanThetaTerm, ← pow_add, hFB n]
  have hsum2 : Summable (fun n : ℤ => (-q) ^ (n.natAbs ^ 2)) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-q) (-q)
      (by simpa [pow_two, neg_mul_neg] using hq2)).congr hterm2
  -- Identification of thetaPhi(-q) with rnote's phiNeg.
  have htheta_phi : thetaPhi (-q) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    rw [thetaPhi, RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg, RNotes.ramanujanTheta]
    exact tsum_congr fun n => (hterm2 n).symm
  have hphi_ne : thetaPhi (-q) ≠ 0 := by
    rw [htheta_phi]
    exact (RNotes.PartII.Chapter02.Entry_2_3_3.sourceDenominators q hq').2.2
  -- Identification of thetaPsi(q^2) with rnote's psi.
  have htheta_psi : thetaPsi (q ^ 2) = RNotes.PartII.Chapter01.Entry_1_6_6.psi (q ^ 2) := by
    rw [thetaPsi, RNotes.PartII.Chapter01.Entry_1_6_6.psi]
    apply tsum_congr
    intro n
    rw [RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm, RNotesQseries.triangular]
  -- The main series, transported from rnote's leftSeries.
  have hleft : HasSum
      (fun n : ℕ => (qPoch (-q) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) (n + 1))) (thetaPsi (q ^ 2) / thetaPhi (-q)) := by
    have h := (RNotes.PartII.Chapter02.Entry_2_3_3.leftTerm_summable q hq').hasSum
    have hid := RNotes.PartII.Chapter02.Entry_2_3_3.identity q hq'
    rw [RNotes.PartII.Chapter02.Entry_2_3_3.statement] at hid
    rw [← htheta_psi, ← htheta_phi] at hid
    rw [← hid]
    rw [RNotes.PartII.Chapter02.Entry_2_3_3.leftSeries]
    convert h using 1
    ext n
    simp [RNotes.PartII.Chapter02.Entry_2_3_3.leftTerm, hqPoch,
      RNotesQseries.triangular]
  exact ⟨hsum1, hsum2, hphi_ne, hleft⟩
