-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:21.557748+00:00
-- url     : https://prove2.me/submissions/21fbdb4f-4eda-474d-a91a-1c613ea5c1e0

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_3_1_b`

Title: The signed specialization of the square-exponent sum.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.1, p. 46, eq. (2.3.2).
Follows from: `RNotes.PartII.Chapter02.Entry_2_3_1.secondRegularLocusIdentity`. rnote proves the second statement on the same domain as the node (norm q < 1, norm (a q) < 1).
Difference: Right-hand series summability follows from firstRightTailTerm_summable at parameters (-a, a); the term equality firstRightTailTerm_specialization holds by rfl.
Difference: Summability of the left series is not exported.
Difference: The node writes 1 - a*s with s a tsum; rnote writes 1 - a * (sum over the right-tail terms), same expression.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    ∃ s : ℂ,
      HasSum (fun n : ℕ => a ^ (n + 1) * q ^ (n + 1) / qPoch (-a * q) q (n + 1)) s ∧
      HasSum (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) /
        qPoch (a ^ 2 * q ^ 2) (q ^ 2) n) (1 - a * s) := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_3_1.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  have hden : RNotes.PartII.Chapter02.Entry_2_3_1.DenominatorAdmissible (-a * q) q := by
    intro n
    apply RNotes.PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-a * q) q
    · rw [show -a * q = -(a * q) by ring, norm_neg]
      exact haq
    · exact hq'
  -- summability of the right tail, via the specialization of the (2.3.1) tail
  have hsumR : Summable
      (fun n : ℕ => RNotes.PartII.Chapter02.Entry_2_3_1.secondRightTailTerm a q n) := by
    have h := RNotes.PartII.Chapter02.Entry_2_3_1.firstRightTailTerm_summable (-a) a q hq' haq hden
    exact h.congr fun n => RNotes.PartII.Chapter02.Entry_2_3_1.firstRightTailTerm_specialization a q n
  -- summability of the left series, from the bounded inverse denominator and the
  -- super-exponential decay of the numerator
  have hsumL : Summable
      (fun n : ℕ => RNotes.PartII.Chapter02.Entry_2_3_1.secondLeftTerm a q n) := by
    have haq2 : ‖a ^ 2 * q ^ 2‖ < 1 := by
      rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring, norm_pow]
      nlinarith [norm_nonneg (a * q), haq]
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      nlinarith [norm_nonneg q, hq]
    have hden2 : ∀ n : ℕ,
        RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n ≠ 0 :=
      fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one
        (a ^ 2 * q ^ 2) (q ^ 2) haq2 hq2 n
    have hinf : RNotes.qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) hq2 hden2
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (a ^ 2 * q ^ 2) (q ^ 2) hq2 hinf
    have hnum : Summable (fun n : ℕ => (‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2)) := by
      have h := RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        (‖a‖ ^ 2) q (sq_nonneg ‖a‖) hq
      refine h.of_nonneg_of_le (fun n => by positivity) ?_
      intro n
      have htri : RNotesQseries.triangular n ≤ n ^ 2 := by
        have h2 := RNotesQseries.two_mul_triangular n
        change 2 * RNotesQseries.triangular n = n * (n + 1) at h2
        have h3 : n * (n + 1) ≤ 2 * n ^ 2 := by
          have hn : n ≤ n ^ 2 := by
            cases n with
            | zero => simp
            | succ n =>
                simp only [Nat.succ_eq_add_one, pow_two]
                nlinarith [Nat.zero_le n]
          nlinarith
        nlinarith
      have hpow : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ (RNotesQseries.triangular n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le htri
      calc
        (‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2) ≤
            (‖a‖ ^ 2) ^ n * ‖q‖ ^ (RNotesQseries.triangular n) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (‖a‖ ^ 2) ^ n * ‖q ^ RNotesQseries.triangular n‖ := by rw [norm_pow]
    refine (hnum.mul_left C).of_norm_bounded ?_
    intro n
    have hnorm : ‖RNotes.PartII.Chapter02.Entry_2_3_1.secondLeftTerm a q n‖ =
        (‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2) *
          ‖(RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n)⁻¹‖ := by
      rw [RNotes.PartII.Chapter02.Entry_2_3_1.secondLeftTerm, div_eq_mul_inv]
      simp [norm_mul, norm_pow, pow_mul]
    rw [hnorm]
    calc
      (‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2) *
          ‖(RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n)⁻¹‖ ≤
          (‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2) * C :=
        mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ = C * ((‖a‖ ^ 2) ^ n * ‖q‖ ^ (n ^ 2)) := by ring
  -- the right series, with the common value s
  have hright : HasSum
      (fun n : ℕ => a ^ (n + 1) * q ^ (n + 1) / qPoch (-a * q) q (n + 1))
      (∑' n : ℕ, RNotes.PartII.Chapter02.Entry_2_3_1.secondRightTailTerm a q n) := by
    have h := hsumR.hasSum
    convert h using 1
    ext n
    simp [RNotes.PartII.Chapter02.Entry_2_3_1.secondRightTailTerm, hqPoch]
  -- the left series, with value 1 - a*s
  have hleft : HasSum
      (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) /
        qPoch (a ^ 2 * q ^ 2) (q ^ 2) n)
      (1 - a * ∑' n : ℕ, RNotes.PartII.Chapter02.Entry_2_3_1.secondRightTailTerm a q n) := by
    have h := hsumL.hasSum
    have hid := RNotes.PartII.Chapter02.Entry_2_3_1.secondRegularLocusIdentity a q hq' haq
    simp only [RNotes.PartII.Chapter02.Entry_2_3_1.secondStatement,
      RNotes.PartII.Chapter02.Entry_2_3_1.secondLeftSeries] at hid
    rw [← hid]
    convert h using 1
    ext n
    simp [RNotes.PartII.Chapter02.Entry_2_3_1.secondLeftTerm, hqPoch]
  exact ⟨_, hright, hleft⟩
