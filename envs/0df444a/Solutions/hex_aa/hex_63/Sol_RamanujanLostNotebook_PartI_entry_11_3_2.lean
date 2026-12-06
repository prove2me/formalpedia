-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:15.62696+00:00
-- url     : https://prove2.me/submissions/06e77935-1f80-4b01-9363-6ef13007df40

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_1c.hex_84.Def_RNotes_PartI_Chapter11_Entry_11_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_3_2`

Title: Rogers–Ramanujan–Slater series identity (11.3.5).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.2, p. 254, eq. (11.3.5).
Follows from: `RNotes.PartI.Chapter11.Entry_11_3_2.entry_11_3_2`, which proves the statement def `RNotes.PartI.Chapter11.Entry_11_3.entry02` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.3.5).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n + 1) ≠ 0` and `thetaPhi (-(q ^ 2)) ≠ 0`.
Difference: the numerator differs in form: rnote has the product `H6 (-q) = (-q; q^6)_∞ (-q^5; q^6)_∞ (q^6; q^6)_∞`; the node has the series `ramanujanTheta q (q ^ 5)`; equal by the Jacobi triple product (`RNotes.Upstream.jacobiTripleProduct`; its fit here is unchecked). The helper module `Entry_11_3_2_Proof` already converts `phi` values to q-products.
Difference: rnote `phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow, `n : ℤ`); platform `thetaPhi` uses the natural exponent `n.natAbs ^ 2`; the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n + 1) ≠ 0) ∧
    thetaPhi (-(q ^ 2)) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) / qPoch q q (2 * n + 1))
      (ramanujanTheta q (q ^ 5) / thetaPhi (-(q ^ 2))) := by
  have hpoch (a r : ℂ) (n : ℕ) :
      qPoch a r n = RNotes.PartI.Chapter11.poch a r n := by
    rfl
  have hfinite (a r : ℂ) (n : ℕ) :
      qPoch a r n = RNotes.Upstream.finiteQPoch a r n :=
    (hpoch a r n).trans
      (RNotes.PartI.Chapter11.Entry_11_3_1.poch_eq_finiteQPoch a r n)
  have htheta (a b : ℂ) :
      ramanujanTheta a b = RNotes.ramanujanTheta a b := by
    rfl
  have hphi (x : ℂ) : thetaPhi x = RNotes.PartI.Chapter11.phi x := by
    unfold thetaPhi RNotes.PartI.Chapter11.phi
    apply tsum_congr
    intro n
    have he : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg n)]
    rw [← zpow_natCast, he]
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartI.Chapter11.Entry_11_3_2_Proof.norm_pow_lt q hq 2 (by decide)
  have hq6 : ‖q ^ 6‖ < 1 :=
    RNotes.PartI.Chapter11.Entry_11_3_2_Proof.norm_pow_lt q hq 6 (by decide)
  have hnum : ramanujanTheta q (q ^ 5) = RNotes.PartI.Chapter11.H6 (-q) := by
    rw [htheta]
    by_cases hq0 : q = 0
    · subst q
      simp [RNotes.ramanujanTheta_right_zero, RNotes.PartI.Chapter11.H6,
        RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    · have hab : q * q ^ 5 = q ^ 6 := by ring
      have habNorm : ‖q * q ^ 5‖ < 1 := by
        rw [hab]
        exact hq6
      rw [RNotes.ramanujanTheta_eq_thetaProduct q (q ^ 5)
        hq0 (pow_ne_zero 5 hq0) habNorm]
      simp only [RNotes.ramanujanThetaProduct, RNotes.PartI.Chapter11.H6,
        hab, show (-q) ^ 5 = -(q ^ 5) by ring,
        show (-q) ^ 6 = q ^ 6 by ring]
  have hden : thetaPhi (-(q ^ 2)) ≠ 0 := by
    rw [hphi, RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-(q ^ 2)) (q ^ 2) hq2
  obtain ⟨D, hD⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hmajor : Summable (fun n : ℕ => ‖q‖ ^ n * (C * D)) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (C * D)
  have hs : Summable (fun n : ℕ =>
      qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) /
        qPoch q q (2 * n + 1)) := by
    refine hmajor.of_norm_bounded ?_
    intro n
    have hn : n ≤ n * (n + 1) := calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    have hp : ‖q‖ ^ (n * (n + 1)) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
    simp only [hfinite, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n‖ *
          ‖q‖ ^ (n * (n + 1)) *
          ‖(RNotes.Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖
          ≤ (C * ‖q‖ ^ n) * D :=
        mul_le_mul
          (mul_le_mul (hC n) hp (pow_nonneg (norm_nonneg q) _) hC0)
          (hD (2 * n + 1)) (norm_nonneg _)
          (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
      _ = ‖q‖ ^ n * (C * D) := by ring
  have hr :
      (∑' n : ℕ, (RNotes.PartI.Chapter11.poch (-(q ^ 2)) (q ^ 2) n *
        q ^ (n * (n + 1)) / RNotes.PartI.Chapter11.poch q q (2 * n + 1))) =
        RNotes.PartI.Chapter11.H6 (-q) /
          RNotes.PartI.Chapter11.phi (-(q ^ 2)) :=
    RNotes.PartI.Chapter11.Entry_11_3_2.entry_11_3_2 q hq
  have he :
      (∑' n : ℕ, (qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) /
        qPoch q q (2 * n + 1))) =
        ramanujanTheta q (q ^ 5) / thetaPhi (-(q ^ 2)) := by
    simpa only [hpoch, hnum, hphi] using hr
  refine ⟨?_, hden, ?_⟩
  · intro n
    rw [hfinite]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n + 1)
  · rw [← he]
    exact hs.hasSum
