-- Prove2me | solution 1 for DiasRalphCVRepeater.repeater_beats_bare_channel
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T04:48:52.032247+00:00
-- url     : https://prove2.me/submissions/3b58f36e-e4e2-4a36-9aef-e8ca380bf239

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel
open DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (6) (p. 3): for every channel transmission `η ∈ (0,1)` and every
one-iteration success probability `P ∈ (0,1]` there is `K` such that for every `k ≥ K`, with
`M = 2^k` links, the error-corrected channel delivers a photon with higher probability than the
bare channel, `√η P_M > η^M`; equivalently `P_M > η^{M − 1/2}`. -/
theorem solution (η P : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hP0 : 0 < P)
    (hP1 : P ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K,
      Real.sqrt η * repeaterSuccess P k > η ^ links k ∧
      repeaterSuccess P k > η ^ ((links k : ℝ) - 1 / 2) := by
  have hL : Real.log P ≤ 0 := Real.log_nonpos hP0.le hP1
  have hM : Real.log η < 0 := Real.log_neg hη0 hη1
  have ha0 : 0 ≤ -Real.log P := by linarith
  have hb : (0:ℝ) < -Real.log η := by linarith
  have hpos : (0:ℝ) < 4 * (-Real.log P + 1) := by linarith
  have key : ∃ K : ℕ, ∀ k ≥ K,
      ((k:ℝ) + 1) * (-Real.log P) < ((2:ℝ) ^ k - 1 / 2) * (-Real.log η) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ) ^ 1 / (2:ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hev := ht.eventually (gt_mem_nhds (div_pos hb hpos))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N + 1, fun k hk => ?_⟩
    have h1 := hN k (by omega)
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_one, div_lt_div_iff₀ (by positivity) hpos] at h1
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h2), mul_nonneg ha0 (sub_nonneg.mpr hk1)]
  obtain ⟨K, hK⟩ := key
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have hlinks : ((links k : ℕ) : ℝ) = (2:ℝ) ^ k := by simp [links]
  constructor
  · unfold repeaterSuccess
    rw [gt_iff_lt, ← Real.log_lt_log_iff (pow_pos hη0 _)
      (mul_pos (Real.sqrt_pos.mpr hη0) (pow_pos hP0 _))]
    rw [Real.log_mul (Real.sqrt_pos.mpr hη0).ne' (pow_pos hP0 _).ne', Real.log_pow,
      Real.log_pow, Real.log_sqrt hη0.le, hlinks]
    push_cast
    nlinarith [h]
  · unfold repeaterSuccess
    rw [gt_iff_lt, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hη0 _) (pow_pos hP0 _),
      Real.log_rpow hη0, Real.log_pow, hlinks]
    push_cast
    nlinarith [h]
