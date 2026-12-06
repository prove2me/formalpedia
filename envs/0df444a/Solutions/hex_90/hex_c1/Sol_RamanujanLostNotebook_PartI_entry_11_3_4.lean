-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:16.820237+00:00
-- url     : https://prove2.me/submissions/9511d3c3-983f-4ac4-a633-6bcce97b703a

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_4d.hex_45.Def_RNotes_PartI_Chapter11_Entry_11_3_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_3_4`

Title: Rogers–Ramanujan–Slater series identity (11.3.8).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.4, p. 255, eq. (11.3.8).
Follows from: `RNotes.PartI.Chapter11.Entry_11_3_4.entry_11_3_4`, which proves the statement def `RNotes.PartI.Chapter11.Entry_11_3.entry04Corrected` of `RNotes/PartI/Chapter11/Statements.lean` (the corrected display (11.3.8) printed by Andrews and Berndt; the def `entry02` named by the generated line is the wrong one).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q n * qPoch (-q) q n ≠ 0` and `thetaPhi (-q) ≠ 0`.
Difference: the numerator differs in form: rnote has `H6 q = (q; q^6)_∞ (q^5; q^6)_∞ (q^6; q^6)_∞`; the node has `ramanujanTheta (-q) (-(q ^ 5))`; equal by the Jacobi triple product (`RNotes.Upstream.jacobiTripleProduct`; its fit here is unchecked).
Difference: rnote `phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow, `n : ℤ`); platform `thetaPhi` uses the natural exponent `n.natAbs ^ 2`; the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry1134_qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem entry1134_phi_bridge (x : ℂ) :
    thetaPhi x = RNotes.PartI.Chapter11.phi x := by
  unfold thetaPhi RNotes.PartI.Chapter11.phi
  apply tsum_congr
  intro n
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    rw [Nat.cast_pow]
    by_cases hn : 0 ≤ n
    · rw [Int.natAbs_of_nonneg hn]
    · have hneg : 0 ≤ -n := by omega
      have he : (n.natAbs : ℤ) = -n := by
        simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg hneg
      rw [he]
      ring
  rw [← zpow_natCast, hsq]

private theorem entry1134_theta_bridge (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-(q ^ 5)) = RNotes.PartI.Chapter11.H6 q := by
  change RNotes.ramanujanTheta (-q) (-(q ^ 5)) = RNotes.PartI.Chapter11.H6 q
  by_cases hq0 : q = 0
  · subst q
    simp [RNotes.ramanujanTheta_right_zero, RNotes.PartI.Chapter11.H6,
      RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have h6 : ‖q ^ 6‖ < 1 :=
      RNotes.PartI.Chapter11.Entry_11_3_1.norm_pow_lt_one_of_disk q hq 6 (by decide)
    have hab : (-q) * (-(q ^ 5)) = q ^ 6 := by ring
    have hp := RNotes.ramanujanTheta_eq_thetaProduct (-q) (-(q ^ 5))
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
      (by rw [hab]; exact h6)
    simpa only [RNotes.ramanujanThetaProduct, hab, neg_neg,
      RNotes.PartI.Chapter11.H6] using hp

private theorem entry1134_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) q (2 * n) * q ^ n /
      (qPoch q q n * qPoch (-q) q n)) := by
  have hQ : ‖q ^ 2‖ < 1 :=
    RNotes.PartI.Chapter11.Entry_11_3_1.norm_pow_lt_one_of_disk q hq 2 (by decide)
  have hterm (n : ℕ) :
      qPoch (-q) q (2 * n) * q ^ n / (qPoch q q n * qPoch (-q) q n) =
        (RNotes.qBinomialCoefficient (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n) * q ^ n := by
    simp only [entry1134_qPoch_eq_finite]
    rw [RNotes.finiteQPoch_mul_neg q q n,
      RNotes.finiteQPoch_even_odd (-q) q n,
      show (-q) * q = -(q ^ 2) by ring]
    unfold RNotes.qBinomialCoefficient
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => RNotes.qBinomialCoefficient (-q) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n)
      ((RNotes.tendsto_qBinomialCoefficient (-q) (q ^ 2) hQ).mul
        (RNotes.tendsto_finiteQPoch_atTop (-(q ^ 2)) (q ^ 2) hQ))).exists_norm_le
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  apply hgeom.of_norm_bounded
  intro n
  rw [hterm n, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩)
    (pow_nonneg (norm_nonneg q) n)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q n * qPoch (-q) q n ≠ 0) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-q) q (2 * n) * q ^ n / (qPoch q q n * qPoch (-q) q n))
      (ramanujanTheta (-q) (-(q ^ 5)) / thetaPhi (-q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [entry1134_qPoch_eq_finite]
    exact mul_ne_zero (RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n)
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
        (by simpa only [norm_neg] using hq) hq n)
  · rw [entry1134_phi_bridge,
      RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
  · have hs := RNotes.PartI.Chapter11.Entry_11_3_4.entry_11_3_4 q
    unfold RNotes.PartI.Chapter11.Entry_11_3.entry04Corrected at hs
    have hsum :
        (∑' n : ℕ, qPoch (-q) q (2 * n) * q ^ n /
          (qPoch q q n * qPoch (-q) q n)) =
          RNotes.PartI.Chapter11.H6 q / RNotes.PartI.Chapter11.phi (-q) :=
      hs (show RNotes.PartI.Chapter11.printedDomain q from hq)
    rw [← entry1134_theta_bridge q hq, ← entry1134_phi_bridge (-q)] at hsum
    rw [← hsum]
    exact (entry1134_summable q hq).hasSum
