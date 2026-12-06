-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:09:06.2532+00:00
-- url     : https://prove2.me/submissions/861f4851-5d6e-45a2-a192-53956729a7bc

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_eb.hex_1a.Def_RNotes_PartI_Chapter11_Entry_11_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_4_1_b`

Title: Corrected Entry 11.4.1, component b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.4.1, p. 256, eq. (11.4.2).
Follows from: `RNotes.PartI.Chapter11.Entry_11_4_1.corrected_part02` (hypothesis `‖q‖ < 1`, right side `theta (-(q ^ 4)) (-(q ^ 3))` over `qPochhammerInfinity (q ^ 2) (q ^ 2)`), the corrected display (11.4.2); this node is part 2 of three. Do not use the statement def `RNotes.PartI.Chapter11.Entry_11_4_1.part02`: it is the printed display with half-integral powers, numerically false (`not_literalStatement` refutes the conjunction of the three printed parts).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n ≠ 0` and `qPochInf (q ^ 2) (q ^ 2) ≠ 0`.
Difference: rnote `theta a b` uses integer exponents `n * (n + 1) / 2`, `n * (n - 1) / 2` (zpow); platform `ramanujanTheta` uses their `Int.toNat`; the exponents are nonnegative, so the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 2) ≠ 0 ∧
    HasSum
      (fun n : ℕ => q ^ (2 * n ^ 2) /
        (qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n))
      (ramanujanTheta (-(q ^ 4)) (-(q ^ 3)) /
        qPochInf (q ^ 2) (q ^ 2)) := by
  have hpoch (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.PartI.Chapter11.poch a b n := by
    rfl
  have hfinite (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
    unfold qPoch
    exact (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have hinf (a b : ℂ) :
      qPochInf a b = RNotes.qPochhammerInfinity a b := by
    rfl
  have htheta (a b : ℂ) :
      ramanujanTheta a b = RNotes.PartI.Chapter11.theta a b := by
    unfold ramanujanTheta RNotes.PartI.Chapter11.theta
    apply tsum_congr
    intro n
    have hf : 0 ≤ n * (n + 1) / 2 :=
      RNotes.thetaForwardInteger_nonneg n
    have hb : 0 ≤ n * (n - 1) / 2 :=
      RNotes.thetaBackwardInteger_nonneg n
    rw [← zpow_natCast a (n * (n + 1) / 2).toNat,
      ← zpow_natCast b (n * (n - 1) / 2).toNat,
      Int.toNat_of_nonneg hf, Int.toNat_of_nonneg hb]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnq : ‖-q‖ < 1 := by
    simpa only [norm_neg] using hq
  have hI := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2) hnq hq2
  have hJ := RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) hq4
  have hs : Summable (fun n : ℕ => q ^ (2 * n ^ 2) /
      (qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n)) := by
    obtain ⟨M, hM⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (-q) (q ^ 2) hq2 hI
    obtain ⟨N, hN⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (q ^ 4) (q ^ 4) hq4 hJ
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
    have hbound (n : ℕ) :
        ‖(qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n)⁻¹‖ ≤
          N * M := by
      simp only [hfinite, mul_inv_rev, norm_mul]
      exact mul_le_mul (hN n) (hM n) (norm_nonneg _) hN0
    have hmajor : Summable (fun n : ℕ => (N * M) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (N * M)
    refine hmajor.of_norm_bounded ?_
    intro n
    have he : n ≤ 2 * n ^ 2 := by
      cases n with
      | zero => simp
      | succ k => nlinarith [Nat.zero_le k]
    have hp : ‖q‖ ^ (2 * n ^ 2) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le he
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ n * (N * M) :=
        mul_le_mul hp (hbound n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = _ := mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [hfinite]
    exact mul_ne_zero
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2) hnq hq2 n)
      (RNotes.finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n)
  · rw [hinf]
    exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  · have ht : (∑' n : ℕ, q ^ (2 * n ^ 2) /
        (qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n)) =
        ramanujanTheta (-(q ^ 4)) (-(q ^ 3)) / qPochInf (q ^ 2) (q ^ 2) := by
      simp only [hpoch, htheta, hinf]
      exact RNotes.PartI.Chapter11.Entry_11_4_1.corrected_part02 q hq
    rw [← ht]
    exact hs.hasSum
