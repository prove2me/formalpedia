-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:23.098256+00:00
-- url     : https://prove2.me/submissions/d1819f07-7fd4-4784-be2d-81962b68e0a8

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_7d.hex_d3.Def_RNotes_PartII_Chapter04_Entry_4_2_8
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_8`

Title: Negative phi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.8, p. 85.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_8.identity`. rnote proves phi(-q^3)/phi(-q) = sum (-1;q)_n q^(n^2)/((q;q)_n (q;q^2)_n) for ‖q‖<1 and phi(-q) <> 0 (`Entry_4_2_8.phiNeg_ne_zero`). The summand is identical. Summability: `Entry_4_2_8.Watson.sourceInfiniteTerm_summable` (module Entry_4_2_8_WatsonLimit).
Difference: rnote states tsum equality; node states HasSum (use the Watson summability lemma).
Difference: rnote writes phi(q) as ramanujanTheta q q (Chapter03.Entry_3_6_4.phi) and phi(-q) as ramanujanTheta (-q) (-q) (Chapter01.Entry_1_4_9.phiNeg); the node uses thetaPhi (sum of q^(n.natAbs^2) over the integers). They agree after the exponent identity n(n+1)/2 + n(n-1)/2 = n^2, which has to be applied when translating.
-/
namespace RamanujanLostNotebook.PartII

private lemma two_mul_thetaForwardInteger (n : ℤ) :
    2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
  unfold RNotes.thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private lemma two_mul_thetaBackwardInteger (n : ℤ) :
    2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
  unfold RNotes.thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

private lemma natAbs_sq_eq_thetaExponents (n : ℤ) :
    n.natAbs ^ 2 = RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n := by
  have hsq : (RNotes.thetaForwardExponent n : ℤ) + RNotes.thetaBackwardExponent n = n ^ 2 := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have h1 : (n.natAbs ^ 2 : ℤ) = n ^ 2 := by
    simpa using (sq_abs n).symm
  have h2 : ((RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n : ℕ) : ℤ) = n ^ 2 := by
    rw [Nat.cast_add, hsq]
  exact_mod_cast (h1.trans h2.symm)

private lemma thetaPhi_neg_eq_phiNeg (x : ℂ) :
    thetaPhi (-x) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg x := by
  unfold thetaPhi RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg RNotes.ramanujanTheta
    RNotes.ramanujanThetaTerm
  apply tsum_congr
  intro n
  rw [natAbs_sq_eq_thetaExponents n, pow_add]

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      qPoch (-1) q n * q ^ (n ^ 2) / (qPoch q q n * qPoch q (q ^ 2) n))
      (thetaPhi (-(q ^ 3)) / thetaPhi (-q)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hphi1 : thetaPhi (-q) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q :=
    thetaPhi_neg_eq_phiNeg q
  have hphi2 : thetaPhi (-(q ^ 3)) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ 3) :=
    thetaPhi_neg_eq_phiNeg (q ^ 3)
  have hne : thetaPhi (-q) ≠ 0 := by
    rw [hphi1]
    exact RNotes.PartII.Chapter04.Entry_4_2_8.phiNeg_ne_zero q hq
  have hsum : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_8.rightTerm q n) := by
    convert RNotes.PartII.Chapter04.Entry_4_2_8.Watson.sourceInfiniteTerm_summable q hq using 1
    ext n
    exact (RNotes.PartII.Chapter04.Entry_4_2_8.sourceInfiniteTerm_eq_rightTerm q n).symm
  have hid := RNotes.PartII.Chapter04.Entry_4_2_8.identity q hq
  refine ⟨hne, ?_⟩
  have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_8.rightTerm q n)
      (RNotes.PartII.Chapter04.Entry_4_2_8.rightSeries q) := hsum.hasSum
  convert hhas using 1
  · ext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_8.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
      hqPoch_prod]
  · rw [← hid, hphi2, hphi1]
