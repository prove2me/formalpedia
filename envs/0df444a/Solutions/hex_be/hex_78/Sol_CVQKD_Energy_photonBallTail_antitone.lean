-- Prove2me | solution 1 for CVQKD.Energy.photonBallTail_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:58.708438+00:00
-- url     : https://prove2.me/submissions/ca37222a-85ff-41bf-acae-bfd6a496323a

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail

noncomputable section

section
/-! The exact integer-shape Gamma tail, using the pinned Gamma probability
measure and its CDF. Only the scalar integral and recurrence needed by the
actual optical ball calculation are developed here. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set ProbabilityTheory
namespace CVQKD.Energy

private theorem integral_exp_neg_mul_pow_succ (k : ℕ) (R : ℝ) :
    (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (k + 1)) =
      (k + 1 : ℝ) * (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ k) -
        Real.exp (-R) * R ^ (k + 1) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ (k + 1) * Real.exp (-x))
      ((k + 1 : ℝ) * (Real.exp (-t) * t ^ k) - Real.exp (-t) * t ^ (k + 1)) t := by
    convert! ((hasDerivAt_id t).pow (k + 1)).mul ((hasDerivAt_id t).neg.exp) using 1
    norm_num
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun t : ℝ => Real.exp (-t) * t ^ j) volume 0 R :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t) * t ^ j)).intervalIntegrable 0 R
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hi k).const_mul (k + 1 : ℝ) |>.sub (hi (k + 1)))
  rw [intervalIntegral.integral_sub ((hi k).const_mul (k + 1 : ℝ)) (hi (k + 1)),
    intervalIntegral.integral_const_mul] at hh
  simp only [zero_pow (by omega : k + 1 ≠ 0), zero_mul, sub_zero] at hh
  linarith

/-- Increasing the photon degree removes exactly the next nonnegative
Poisson-series term. The Gamma shape is `m+L`, not `m+L+1`. -/
private theorem photonBallTail_succ {m : ℕ} (hm : 1 ≤ m) (L : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    photonBallTail m (L + 1) R = photonBallTail m L R -
      Real.exp (-R) * R ^ (m + L) / ((m + L).factorial : ℝ) := by
  rw [photonBallTail_eq_intervalIntegral hm _ hR, photonBallTail_eq_intervalIntegral hm _ hR]
  let k := m + L - 1
  have hk : m + L = k + 1 := by dsimp [k]; omega
  have hk' : m + (L + 1) - 1 = k + 1 := by dsimp [k]; omega
  change ((m + (L + 1) - 1).factorial : ℝ)⁻¹ *
    (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ (m + (L + 1) - 1)) =
    (k.factorial : ℝ)⁻¹ * (∫ t in (0 : ℝ)..R, Real.exp (-t) * t ^ k) -
      Real.exp (-R) * R ^ (m + L) / ((m + L).factorial : ℝ)
  rw [hk', hk, integral_exp_neg_mul_pow_succ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
end CVQKD.Energy
end

/-! The exact integer-shape Gamma tail, using the pinned Gamma probability
measure and its CDF. Only the scalar integral and recurrence needed by the
actual optical ball calculation are developed here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set ProbabilityTheory
open CVQKD
open CVQKD.Energy

theorem solution {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    Antitone (fun L : ℕ => photonBallTail m L R) := by
  apply antitone_nat_of_succ_le
  intro L
  rw [photonBallTail_succ hm L hR]
  exact sub_le_self _ (by positivity)
