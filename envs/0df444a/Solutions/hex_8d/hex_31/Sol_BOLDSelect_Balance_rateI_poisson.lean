-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:31:06.980001+00:00
-- url     : https://prove2.me/submissions/aaf35178-d528-40c5-9305-a5c4be9e5cca

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma poi_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma poi_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (poi_hasSum r γ).summable,
    (poi_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma poi_logMGF (r : ℝ≥0) (γ : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) id γ =
      (((r : ℝ) * (Real.exp γ - 1) : ℝ) : EReal) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  simp only [id]
  rw [poi_lintegral, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

lemma poi_sup_pos (r : ℝ≥0) (hr : 0 < (r : ℝ)) (u : ℝ) (hu : 0 < u) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) id γ) =
      ((u * Real.log (u / r) - u + r : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    rw [poi_logMGF, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    -- `r e^γ = u e^t` with `t = γ - log (u/r)`
    have hq : 0 < u / r := div_pos hu hr
    have he : (r : ℝ) * Real.exp γ = u * Real.exp (γ - Real.log (u / r)) := by
      rw [Real.exp_sub, Real.exp_log hq]; field_simp
    have h1 := Real.add_one_le_exp (γ - Real.log (u / r))
    nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
  · refine le_trans (le_of_eq ?_) (le_iSup _ (Real.log (u / r)))
    rw [poi_logMGF, ← EReal.coe_sub, Real.exp_log (div_pos hu hr)]
    congr 1
    field_simp
    ring

lemma poi_sup_zero (r : ℝ≥0) :
    (⨆ γ : ℝ, ((γ * 0 : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) id γ) =
      ((r : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    rw [poi_logMGF, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have := Real.exp_pos γ
    have : (0 : ℝ) ≤ r := r.2
    nlinarith
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨z, hcz, hzr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hz' : z < (r : ℝ) := EReal.coe_lt_coe_iff.1 hzr
    have hr0 : (0 : ℝ) ≤ r := r.2
    set γ := Real.log (((r : ℝ) - z) / (2 * r)) with hγ
    have hlt : (r : ℝ) * Real.exp γ < r - z := by
      rcases eq_or_lt_of_le hr0 with h | h
      · rw [← h]; linarith
      · rw [hγ, Real.exp_log (div_pos (by linarith) (by positivity))]
        field_simp
        linarith
    refine lt_of_lt_of_le hcz (le_trans ?_ (le_iSup _ γ))
    rw [poi_logMGF, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

lemma poi_sup_neg (r : ℝ≥0) (u : ℝ) (hu : u < 0) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) id γ) =
      ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set γ := (|y| + 1) / u with hγ
  have hγ0 : γ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hu.le
  refine lt_of_lt_of_le ?_ (le_iSup _ γ)
  rw [poi_logMGF, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have e : γ * u = |y| + 1 := by rw [hγ]; field_simp [hu.ne]
  have h1 : Real.exp γ ≤ 1 := Real.exp_le_one_iff.2 hγ0
  have hr0 : (0 : ℝ) ≤ r := r.2
  have : (r : ℝ) * (Real.exp γ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
  linarith [le_abs_self y]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ =
      if 0 < u then ((u * Real.log (u / θ) - u + θ : ℝ) : EReal)
      else if u = 0 then ((θ : ℝ) : EReal) else ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  rw [hFam, if_pos hθ]
  have hr : ((θ.toNNReal : ℝ≥0) : ℝ) = θ := Real.coe_toNNReal θ hθ.le
  split_ifs with hu hu0
  · rw [poi_sup_pos θ.toNNReal (by rw [hr]; exact hθ) u hu, hr]
  · subst hu0; rw [poi_sup_zero, hr]
  · exact poi_sup_neg θ.toNNReal u (lt_of_le_of_ne (not_lt.1 hu) hu0)
