-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:27:17.925015+00:00
-- url     : https://prove2.me/submissions/ff84e7be-c814-4374-b387-ab65d77fe04c

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_e9.hex_8b.Def_RNotes_PartI_Chapter11_Entry_11_3_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_3_5`

Title: Rogers–Ramanujan–Slater series identity (11.3.10).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.5, p. 255, eq. (11.3.10).
Follows from: `RNotes.PartI.Chapter11.Entry_11_3_5.entry_11_3_5`, which proves the statement def `RNotes.PartI.Chapter11.Entry_11_3.entry05` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.3.10).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n) ≠ 0` and `thetaPhi (-q) ≠ 0`.
Difference: the numerator differs in form: rnote has `J6 (-q) = (q; -q^3)_∞ (-q^2; -q^3)_∞ (-q^3; -q^3)_∞`; the node has `ramanujanTheta (-q) (q ^ 2)`; equal by the Jacobi triple product (`RNotes.Upstream.jacobiTripleProduct`; its fit here is unchecked).
Difference: rnote `phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow, `n : ℤ`); platform `thetaPhi` uses the natural exponent `n.natAbs ^ 2`; the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n) ≠ 0) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ n / qPoch q q (2 * n))
      (ramanujanTheta (-q) (q ^ 2) / thetaPhi (-q)) := by
  have hpoch (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.PartI.Chapter11.poch a b n := by
    rfl
  have hfinite (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
    unfold qPoch
    exact (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have htheta (a b : ℂ) :
      ramanujanTheta a b = RNotes.ramanujanTheta a b := by
    rfl
  have hphi (x : ℂ) : thetaPhi x = RNotes.PartI.Chapter11.phi x := by
    unfold thetaPhi RNotes.PartI.Chapter11.phi
    apply tsum_congr
    intro n
    have he : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      push_cast
      rw [sq_abs]
    rw [← he, zpow_natCast]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnum : ramanujanTheta (-q) (q ^ 2) =
      RNotes.PartI.Chapter11.J6 (-q) := by
    rw [htheta]
    by_cases hq0 : q = 0
    · subst q
      simp [RNotes.ramanujanTheta_right_zero, RNotes.PartI.Chapter11.J6,
        RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    · have hab_eq : (-q) * q ^ 2 = (-q) ^ 3 := by ring
      have hab : ‖(-q) * q ^ 2‖ < 1 := by
        rw [hab_eq, norm_pow, norm_neg]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      rw [RNotes.ramanujanTheta_eq_thetaProduct (-q) (q ^ 2)
        (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hq0) hab]
      simp only [RNotes.ramanujanThetaProduct, RNotes.PartI.Chapter11.J6,
        hab_eq, show (-q) ^ 2 = q ^ 2 by ring]
  have hphine : thetaPhi (-q) ≠ 0 := by
    rw [hphi, RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
  have hs : Summable (fun n : ℕ =>
      qPoch (-q) (q ^ 2) n * q ^ n / qPoch q q (2 * n)) := by
    obtain ⟨M, hM⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
        (-q) (q ^ 2) hq2
    obtain ⟨N, hN⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        q q hq (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hmajor : Summable (fun n : ℕ => (M * N) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (M * N)
    refine hmajor.of_norm_bounded ?_
    intro n
    simp only [hfinite, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ (M * ‖q‖ ^ n) * N := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg q) n))
          (hN (2 * n)) (norm_nonneg _)
          (mul_nonneg hM0 (pow_nonneg (norm_nonneg q) n))
      _ = _ := by ring
  refine ⟨?_, hphine, ?_⟩
  · intro n
    rw [hfinite]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq (2 * n)
  · have ht : (∑' n : ℕ,
        qPoch (-q) (q ^ 2) n * q ^ n / qPoch q q (2 * n)) =
        RNotes.PartI.Chapter11.J6 (-q) / RNotes.PartI.Chapter11.phi (-q) := by
      simp only [hpoch]
      exact RNotes.PartI.Chapter11.Entry_11_3_5.entry_11_3_5 q hq
    rw [hnum, hphi, ← ht]
    exact hs.hasSum
