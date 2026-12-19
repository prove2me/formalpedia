-- Prove2me | solution 1 for Gaps246.dyadic_prime_count
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:08:46.714943+00:00
-- url     : https://prove2.me/submissions/c1cd20fd-4929-4572-88b9-6389a5d8e0e9

import Mathlib
import Theorems.hex_7c.hex_fa.Thm_MediumPNT
/- Adapted from Axiom Math PrimeGapsLib (Apache 2.0), NumberTheory/PNT and DyadicPNT. -/
set_option maxHeartbeats 1600000
section


open Nat Real Filter Asymptotics
open scoped Chebyshev

namespace PNT

/-- `π(N) = N/log N + O(N/(log N)^2) as N → ∞`. -/
theorem primeCounting :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, |primeCounting N - N / Real.log N| ≤ C * N / Real.log N ^ 2 := by
  obtain ⟨c, hc, hmedium⟩ := MediumPNT
  have ht : Tendsto (fun x : ℝ ↦ log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_log_atTop
  have hdecay' : (fun x : ℝ ↦ rexp (-c * log x ^ ((1 : ℝ) / 10))) =O[atTop]
      (fun x ↦ 1 / log x) := by
    apply ((isLittleO_exp_neg_mul_rpow_atTop hc (-10)).isBigO.comp_tendsto ht).congr'
    · aesop
    · filter_upwards [eventually_gt_atTop 1] with x hx
      dsimp
      rw [Real.rpow_neg (Real.rpow_pos_of_pos (log_pos hx) _).le,
        ← Real.rpow_mul (log_nonneg hx.le)]
      norm_num
  have hpsi : (Chebyshev.psi - id) =O[atTop] (fun x : ℝ ↦ x / log x) :=
    hmedium.trans <| by
      simpa only [one_div, div_eq_mul_inv, one_mul] using
        (isBigO_refl (fun x : ℝ ↦ x) atTop).mul hdecay'
  have hdiff : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop] (fun x ↦ x / log x) := by
    rw [isBigO_iff']
    refine ⟨2, by positivity, ?_⟩
    have hsmall :=
      (isLittleO_log_rpow_rpow_atTop 2 (by positivity : (0 : ℝ) < 1 / 2)).bound one_pos
    filter_upwards [eventually_ge_atTop 2, hsmall] with x hx hs
    have hsqrt : log x ^ 2 ≤ √x := by
      rw [sqrt_eq_rpow]
      simpa [norm_eq_abs, abs_of_nonneg (log_nonneg (show (1 : ℝ) ≤ x by linarith)),
        abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x) _)] using hs
    rw [norm_eq_abs, norm_eq_abs]
    calc |Chebyshev.psi x - Chebyshev.theta x|
        ≤ 2 * √x * log x :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
      _ ≤ 2 * (x / log x) := by
        rw [show 2 * √x * log x = 2 * (√x * log x) by ring,
          mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 2)]
        refine (le_div_iff₀ (log_pos (by linarith))).2 ?_
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity),
          Real.log_pos (show (1 : ℝ) < x by linarith)]
      _ = 2 * |x / log x| := by
        rw [abs_of_pos (div_pos (by positivity) (log_pos (by linarith)))]
  have htheta : (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] (fun x ↦ x / log x) :=
    (hpsi.sub hdiff).congr' (by aesop) .rfl
  have htheta_div := htheta.mul (isBigO_refl (fun x : ℝ ↦ 1 / log x) atTop)
  have htheta_div' : (fun x : ℝ ↦ Chebyshev.theta x / log x - x / log x) =O[atTop]
        (fun x ↦ x / log x ^ 2) := by
    grind
  have hfinal : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / log x) =O[atTop]
        (fun x ↦ x / log x ^ 2) :=
    (Chebyshev.primeCounting_sub_theta_div_log_isBigO.add htheta_div').congr' (by aesop) .rfl
  have hnat := hfinal.comp_tendsto tendsto_natCast_atTop_atTop
  rw [isBigO_iff] at hnat
  obtain ⟨C, hC⟩ := hnat
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨C, N₀, fun N hN ↦ ?_⟩
  have h := hN₀ N hN
  simp only [Function.comp_apply, Nat.floor_natCast, norm_eq_abs] at h
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) (sq_nonneg (log (N : ℝ))))] at h
  grind

end PNT

end


open Real Filter Asymptotics
open scoped Chebyshev

namespace PNT

private lemma dyadic_main_term {N : ℕ} (hN : 2 ≤ N) :
    |(2 * N : ℝ) / log (2 * N) - 2 * N / log N| ≤ 2 * log 2 * N / log N ^ 2 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogNpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hlogmul : log (2 * N : ℝ) = log 2 + log N := log_mul (by positivity) hNpos.ne'
  rw [hlogmul]
  have hlog2pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have heq : (2 * N : ℝ) / (log 2 + log N) - 2 * N / log N =
      -(2 * N * log 2 / ((log 2 + log N) * log N)) := by grind
  rw [heq, abs_neg, abs_of_pos (div_pos (mul_pos (by positivity) hlog2pos)
    (mul_pos (by positivity) hlogNpos))]
  have hden : log (N : ℝ) ^ 2 ≤ (log 2 + log N) * log N := by nlinarith
  calc 2 * N * log 2 / ((log 2 + log N) * log N)
      ≤ 2 * N * log 2 / log N ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogNpos) hden
    _ = 2 * log 2 * N / log N ^ 2 := by ring


end PNT
theorem solution : ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    |((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) - N / Real.log N| ≤
      C * N / Real.log N ^ 2 := by
  obtain ⟨C, N₀, hC⟩ := PNT.primeCounting
  refine ⟨3 * |C| + 2 * log 2, max N₀ 2, fun N hN ↦ ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left ..) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right ..) hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogNpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN2)
  have hlogmono : log (N : ℝ) ≤ log (2 * N : ℝ) := log_le_log hNpos (by nlinarith)
  have habs : C ≤ |C| := le_abs_self C
  have hCN' : |(N.primeCounting : ℝ) - N / log N| ≤ |C| * N / log N ^ 2 :=
    (hC N hN₀).trans (by gcongr)
  have hC2N := hC (2 * N) (hN₀.trans (by omega))
  push_cast at hC2N
  have hC2N' : |((2 * N).primeCounting : ℝ) - (2 * N) / log (2 * N)| ≤ 2 * |C| * N / log N ^ 2 :=
    hC2N.trans <| calc
      C * (2 * N : ℝ) / log (2 * N : ℝ) ^ 2 ≤ |C| * (2 * N : ℝ) / log (N : ℝ) ^ 2 := by gcongr
      _ = 2 * |C| * N / log N ^ 2 := by ring
  have hmain := PNT.dyadic_main_term hN2
  grind
