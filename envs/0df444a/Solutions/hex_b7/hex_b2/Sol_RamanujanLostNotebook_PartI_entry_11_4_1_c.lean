-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_4_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:09:07.261112+00:00
-- url     : https://prove2.me/submissions/a88a3336-245c-4154-bb38-7cdf8d7bc4d2

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_eb.hex_1a.Def_RNotes_PartI_Chapter11_Entry_11_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_4_1_c`

Title: Corrected Entry 11.4.1, component c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.4.1, p. 256, eq. (11.4.3).
Follows from: `RNotes.PartI.Chapter11.Entry_11_4_1.corrected_part03` (hypothesis `‖q‖ < 1`, right side `theta (-(q ^ 6)) (-q)` over `qPochhammerInfinity (q ^ 2) (q ^ 2)`), the corrected display (11.4.3); this node is part 3 of three. Do not use the statement def `RNotes.PartI.Chapter11.Entry_11_4_1.part03`: it is the printed display with half-integral powers, numerically false (`not_literalStatement` refutes the conjunction of the three printed parts).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch (-q) (q ^ 2) (n + 1) * qPoch (q ^ 4) (q ^ 4) n ≠ 0` and `qPochInf (q ^ 2) (q ^ 2) ≠ 0`.
Difference: rnote `theta a b` uses integer exponents `n * (n + 1) / 2`, `n * (n - 1) / 2` (zpow); platform `ramanujanTheta` uses their `Int.toNat`; the exponents are nonnegative, so the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry1141c_qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem entry1141c_theta_bridge (a b : ℂ) :
    RNotes.PartI.Chapter11.theta a b = ramanujanTheta a b := by
  change RNotes.PartI.Chapter11.theta a b = RNotes.ramanujanTheta a b
  unfold RNotes.PartI.Chapter11.theta RNotes.ramanujanTheta
  apply tsum_congr
  intro k
  unfold RNotes.ramanujanThetaTerm
  have hf := RNotes.thetaForwardExponent_cast k
  have hb := RNotes.thetaBackwardExponent_cast k
  unfold RNotes.thetaForwardInteger at hf
  unfold RNotes.thetaBackwardInteger at hb
  rw [← hf, ← hb, zpow_natCast, zpow_natCast]

private theorem entry1141c_summable (q : ℂ) (hq : ‖q‖ < 1)
    (h2 : ‖q ^ 2‖ < 1) (h4 : ‖q ^ 4‖ < 1) :
    Summable (fun n : ℕ => q ^ (2 * n * (n + 1)) /
      (qPoch (-q) (q ^ 2) (n + 1) * qPoch (q ^ 4) (q ^ 4) n)) := by
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (q ^ 2) h2
      (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2) hneg h2)
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) h4
      (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) h4)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgeom : Summable (fun n : ℕ => (A * B) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (A * B)
  apply hgeom.of_norm_bounded
  intro n
  have hn : n ≤ 2 * n * (n + 1) := by
    nlinarith [Nat.zero_le (n * n)]
  have hp : ‖q‖ ^ (2 * n * (n + 1)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  simp only [entry1141c_qPoch_eq_finite, div_eq_mul_inv, mul_inv_rev,
    norm_mul, norm_pow]
  calc
    _ ≤ ‖q‖ ^ n * (B * A) := by
      exact mul_le_mul hp
        (mul_le_mul (hB n) (hA (n + 1)) (norm_nonneg _) hB0)
        (by positivity) (by positivity)
    _ = (A * B) * ‖q‖ ^ n := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      qPoch (-q) (q ^ 2) (n + 1) * qPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 2) ≠ 0 ∧
    HasSum
      (fun n : ℕ => q ^ (2 * n * (n + 1)) /
        (qPoch (-q) (q ^ 2) (n + 1) * qPoch (q ^ 4) (q ^ 4) n))
      (ramanujanTheta (-(q ^ 6)) (-q) /
        qPochInf (q ^ 2) (q ^ 2)) := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [entry1141c_qPoch_eq_finite]
    exact mul_ne_zero
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
        (by simpa only [norm_neg] using hq) h2 (n + 1))
      (RNotes.finiteEulerPochhammer_ne_zero (q ^ 4) h4 n)
  · change RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0
    exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) h2
  · have h := RNotes.PartI.Chapter11.Entry_11_4_1.corrected_part03 q hq
    rw [entry1141c_theta_bridge] at h
    have he :
        (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
          (qPoch (-q) (q ^ 2) (n + 1) * qPoch (q ^ 4) (q ^ 4) n)) =
          ramanujanTheta (-(q ^ 6)) (-q) /
            qPochInf (q ^ 2) (q ^ 2) := h
    rw [← he]
    exact (entry1141c_summable q hq h2 h4).hasSum
