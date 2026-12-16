-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:15.640842+00:00
-- url     : https://prove2.me/submissions/0d468d8f-7ed4-4f61-8394-e7504ff45c9c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_7`

Title: Phi over psi series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.7, p. 85.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_7.identity`. rnote proves phi(q^3)/psi(q) = sum (-1)^n (q;q^2)_n q^(n^2)/(q^4;q^4)_n for ‖q‖<1 (via Watson's transformation), and psi q <> 0 (`Entry_4_2_7.psi_ne_zero`). Summability of the summand is `RNotes.PartII.Chapter04.Entry_4_2_7.Watson.sourceInfiniteTerm_summable` (sourceInfiniteTerm equals rightTerm: `sourceInfiniteTerm_eq_rightTerm`).
Difference: rnote states tsum equality; node states HasSum (combine with Watson.sourceInfiniteTerm_summable).
Difference: rnote writes phi(q) as ramanujanTheta q q (Chapter03.Entry_3_6_4.phi) and phi(-q) as ramanujanTheta (-q) (-q) (Chapter01.Entry_1_4_9.phiNeg); the node uses thetaPhi (sum of q^(n.natAbs^2) over the integers). They agree after the exponent identity n(n+1)/2 + n(n-1)/2 = n^2, which has to be applied when translating.
Difference: rnote's psi q is the sum of q^(RNotesQseries.triangular n) (equal to n(n+1)/2), and rnote's ramanujanTheta (RNotes.ramanujanTheta, Foundation) uses the same Int.toNat exponent form as the platform.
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

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)
      (thetaPhi (q ^ 3) / thetaPsi q) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hpsi : thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
    rfl
  have hphi : thetaPhi (q ^ 3) = RNotes.PartII.Chapter03.Entry_3_6_4.phi (q ^ 3) := by
    unfold thetaPhi RNotes.PartII.Chapter03.Entry_3_6_4.phi RNotes.ramanujanTheta
      RNotes.ramanujanThetaTerm
    apply tsum_congr
    intro n
    have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      rcases Int.natAbs_eq n with h | h
      · exact congrArg (fun x : ℤ => x ^ 2) h
      · calc
          n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 := congrArg (fun x : ℤ => x ^ 2) h
          _ = _ := neg_sq _
    have hsq : (RNotes.thetaForwardExponent n : ℤ) + RNotes.thetaBackwardExponent n = n ^ 2 := by
      rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
      nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
    have hsq' : n.natAbs ^ 2 = RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n := by
      have h1 : (n.natAbs ^ 2 : ℤ) = n ^ 2 := by
        simpa using (sq_abs n).symm
      have h2 : ((RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n : ℕ) : ℤ) = n ^ 2 := by
        rw [Nat.cast_add, hsq]
      exact_mod_cast (h1.trans h2.symm)
    rw [hsq', pow_add]
  have hne : thetaPsi q ≠ 0 := by
    rw [hpsi]
    exact RNotes.PartII.Chapter04.Entry_4_2_7.psi_ne_zero q hq
  have hsum : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_7.rightTerm q n) := by
    convert RNotes.PartII.Chapter04.Entry_4_2_7.Watson.sourceInfiniteTerm_summable q hq using 1
    ext n
    exact (RNotes.PartII.Chapter04.Entry_4_2_7.sourceInfiniteTerm_eq_rightTerm q n).symm
  have hid := RNotes.PartII.Chapter04.Entry_4_2_7.identity q hq
  refine ⟨hne, ?_⟩
  have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_7.rightTerm q n)
      (RNotes.PartII.Chapter04.Entry_4_2_7.rightSeries q) := hsum.hasSum
  convert hhas using 1
  · ext n
    simp only [RNotes.PartII.Chapter04.Entry_4_2_7.rightTerm, qPoch, RNotes.Upstream.finiteQPoch,
      hqPoch_prod]
  · rw [← hid, hphi, hpsi]
