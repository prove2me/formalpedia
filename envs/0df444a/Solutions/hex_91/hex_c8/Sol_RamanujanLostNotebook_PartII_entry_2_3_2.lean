-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:25.276713+00:00
-- url     : https://prove2.me/submissions/6d239c72-206b-41ad-8e8e-adc0631e50ee

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_33.hex_b7.Def_RNotes_PartII_Chapter02_Entry_2_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_3_2`

Title: A q-hypergeometric expression for the phi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.2, p. 47.
Follows from: `RNotes.PartII.Chapter02.Entry_2_3_2.identity`. rnote proves leftSeries q = phiNeg(-q) / phiNeg q on norm q < 1, which is thetaPhi q / thetaPhi(-q) in the node's notation. It exports leftTerm_summable and sourceDenominators (nonvanishing of both finite products and of phiNeg q).
Difference: Node's thetaPhi q is ramanujanTheta q q in rnote and thetaPhi(-q) is its phiNeg; the identification is by definition unfolding.
Difference: Summability conjuncts for the theta series come from the Foundation lemma thetaSummable_of_norm_mul_lt_one, not this module.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => q ^ (k.natAbs ^ 2)) ∧
    Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => (qPoch (-1) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) (thetaPhi q / thetaPhi (-q)) := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_3_2.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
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
  have hterm1 : ∀ n : ℤ, RNotes.ramanujanThetaTerm q q n = q ^ (n.natAbs ^ 2) := by
    intro n
    rw [RNotes.ramanujanThetaTerm, ← pow_add, hFB n]
  have hterm2 : ∀ n : ℤ,
      RNotes.ramanujanThetaTerm (-q) (-q) n = (-q) ^ (n.natAbs ^ 2) := by
    intro n
    rw [RNotes.ramanujanThetaTerm, ← pow_add, hFB n]
  -- Summability of the two theta series.
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q, hq]
  have hsum1 : Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one q q (by simpa [pow_two] using hq2)).congr hterm1
  have hsum2 : Summable (fun n : ℤ => (-q) ^ (n.natAbs ^ 2)) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-q) (-q)
      (by simpa [pow_two, neg_mul_neg] using hq2)).congr hterm2
  -- Identification of thetaPhi with rnote's phiNeg.
  have htheta_pos : thetaPhi q = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (-q) := by
    rw [thetaPhi, RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg, RNotes.ramanujanTheta]
    simp only [neg_neg]
    exact tsum_congr fun n => (hterm1 n).symm
  have htheta_neg : thetaPhi (-q) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    rw [thetaPhi, RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg, RNotes.ramanujanTheta]
    exact tsum_congr fun n => (hterm2 n).symm
  have hphi_ne : thetaPhi (-q) ≠ 0 := by
    rw [htheta_neg]
    exact (RNotes.PartII.Chapter02.Entry_2_3_2.sourceDenominators q hq').2.2
  -- The main series, transported from rnote's leftSeries.
  have hleft : HasSum
      (fun n : ℕ => (qPoch (-1) q n) ^ 2 * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) n)) (thetaPhi q / thetaPhi (-q)) := by
    have h := (RNotes.PartII.Chapter02.Entry_2_3_2.leftTerm_summable q hq').hasSum
    have hid := RNotes.PartII.Chapter02.Entry_2_3_2.identity q hq'
    rw [RNotes.PartII.Chapter02.Entry_2_3_2.statement] at hid
    rw [← htheta_pos, ← htheta_neg] at hid
    rw [← hid]
    rw [RNotes.PartII.Chapter02.Entry_2_3_2.leftSeries]
    convert h using 1
    ext n
    simp [RNotes.PartII.Chapter02.Entry_2_3_2.leftTerm, hqPoch,
      RNotesQseries.triangular]
  exact ⟨hsum1, hsum2, hphi_ne, hleft⟩
