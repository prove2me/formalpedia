-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:27.006456+00:00
-- url     : https://prove2.me/submissions/3ebfc317-6c17-488d-99ab-41da72df8090

import Theorems.hex_2f.hex_8b.Thm_STOC2027BoolCSP_Approximation_proposition_4_2
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt
import Theorems.hex_da.hex_8d.Thm_STOC2027BoolCSP_Approximation_lemma_4_3
import Theorems.hex_85.hex_3f.Thm_STOC2027BoolCSP_Approximation_eq_16_tilt_param
import Theorems.hex_6f.hex_6f.Thm_STOC2027BoolCSP_Approximation_eq_15_mills_shift
import Theorems.hex_7f.hex_d3.Thm_STOC2027BoolCSP_Approximation_eq_19_scalar_estimate

open MeasureTheory ProbabilityTheory Matrix STOC2027BoolCSP.Approximation

/-- A positive-definite centered Gaussian gives positive mass to the nonnegative orthant. -/
private theorem orthantProb_pos {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef) :
    0 < orthantProb R := by
  classical
  obtain ⟨c, hc, hcle⟩ := WeakSimplex.exists_pos_le_gaussianDensityRatio_on_box hR 1
  let f : Fin m → ℝ → ℝ := fun _ => (Set.Ici (0 : ℝ)).indicator 1
  have hmeas : ∀ i, Measurable (f i) := fun _ =>
    (measurable_const.indicator measurableSet_Ici)
  have hnn : ∀ i x, 0 ≤ f i x := fun _ x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hbdd : ∀ i, Bornology.IsBounded (Set.range (f i)) := by
    intro i
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [f, hx]
  have key := WeakSimplex.mul_prod_setIntegral_le_integral_of_le_gaussianDensityRatio_on_box
    hR 1 f hmeas hnn hbdd hc.le hcle
  have hprod : ∀ x : EuclideanSpace ℝ (Fin m), ∏ i, f i (x i) =
      ({x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i}).indicator 1 x := by
    intro x
    by_cases hx : ∀ i, 0 ≤ x i
    · simp [f, hx, Set.indicator]
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      rw [Set.indicator_of_notMem (by simpa using ⟨j, hj⟩)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, Set.indicator, not_le.mpr hj])
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i} := by
    have : {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
  have hint : ∫ x, ∏ i, f i (x i) ∂multivariateGaussian 0 R = orthantProb R := by
    simp_rw [hprod]
    rw [integral_indicator_one hset]
    rfl
  have hfac : ∀ i, 0 < ∫ z in Set.Icc (-1) 1, f i z ∂gaussianReal 0 1 := by
    intro i
    haveI : (gaussianReal 0 1).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    have h1 : ∫ z in Set.Icc (-1) 1, f i z ∂gaussianReal 0 1 =
        (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1 ∩ Set.Ici 0) := by
      simp only [f]
      rw [integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici,
        Set.inter_comm]
    rw [h1]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 ∩ Set.Ici 0 := by
      intro x hx; exact ⟨⟨by linarith [hx.1], hx.2.le⟩, hx.1.le⟩
    have hpos : 0 < (gaussianReal 0 1) (Set.Ioo (0 : ℝ) 1) :=
      (Measure.measure_Ioo_pos _).2 (by norm_num)
    exact ENNReal.toReal_pos (ne_of_gt (hpos.trans_le (measure_mono hsub)))
      (measure_ne_top _ _)
  rw [← hint]
  exact (mul_pos hc (Finset.prod_pos fun i _ => hfac i)).trans_le key

theorem solution (m : ℕ) (hm : 6 ≤ m) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR_pd : R.PosDef) (hR_diag : ∀ i, R i i = 1)
    (hRJ : (R - (Real.pi / m * q + (1 - Real.pi / m) / m) • onesMat m).PosSemidef) :
    (m : ℝ) * q / 2 ^ m ≤ orthantProb R := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hP0 : 0 ≤ orthantProb R := by
    unfold orthantProb; exact measureReal_nonneg
  rcases hq0.lt_or_eq with hq | hq
  swap
  · subst hq; simpa using hP0
  set t : ℝ := m * q with ht
  have ht0 : 0 < t := mul_pos hmpos hq
  have htm : t ≤ m := by
    calc t = m * q := rfl
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hq1 hmpos.le
      _ = m := mul_one _
  set η : ℝ := Real.pi / m * q + (1 - Real.pi / m) / m with hη
  set A : ℝ := 1 + Real.pi / m * (t - 1) with hA
  have hAη : A = m * η := by
    simp only [hA, hη, ht]; field_simp; ring
  have hpim : Real.pi / m < 1 := by
    rw [div_lt_one hmpos]; linarith
  have hη0 : 0 < η := by
    have h1 : 0 ≤ Real.pi / m * q := mul_nonneg (div_nonneg hpi0.le hmpos.le) hq.le
    have h2 : 0 < (1 - Real.pi / m) / m := div_pos (by linarith) hmpos
    linarith
  have hA0 : 0 < A := by rw [hAη]; exact mul_pos hmpos hη0
  obtain ⟨z, hz⟩ := eq_19_scalar_estimate m hm t ht0 htm
  set Φz := cdf (gaussianReal 0 1) z with hΦz
  set lam := phi z / Φz with hlam
  set b := z + lam with hb
  have hb0 : 0 < b := (eq_15_mills_shift).1 z
  obtain ⟨_, hF⟩ := eq_16_tilt_param z
  have hΦpos : 0 < Φz := by
    have h := WeakSimplex.normalCDF_pos z
    have h2 := WeakSimplex.normalCDF_eq_measure_Iic z
    rw [hΦz, cdf_eq_real, measureReal_def, ← h2, ENNReal.toReal_ofReal h.le]
    exact h
  obtain ⟨bstar, _, hmax, hval⟩ := proposition_4_2 m R hR_pd hR_diag
  have hpot : potential R (fun _ => b) ≤ Real.log (orthantProb R) :=
    (hmax _ (fun _ => hb0)).trans hval
  have h43 := lemma_4_3 m R hR_pd η hη0 hRJ
  have hpot_eq : potential R (fun _ => b) =
      m * Fpot b - 1 / 2 * (b ^ 2 * ((fun _ => (1 : ℝ)) ⬝ᵥ (R⁻¹ *ᵥ fun _ => (1 : ℝ)))) := by
    unfold potential
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    have : (fun _ : Fin m => b) = b • (fun _ => (1 : ℝ)) := by ext; simp
    rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hquad : b ^ 2 * ((fun _ => (1 : ℝ)) ⬝ᵥ (R⁻¹ *ᵥ fun _ => (1 : ℝ))) ≤ b ^ 2 * η⁻¹ :=
    mul_le_mul_of_nonneg_left h43 (sq_nonneg b)
  have hlogP : Real.log t - m * Real.log 2 ≤ Real.log (orthantProb R) := by
    have hmlog2 : (m : ℝ) * Real.log (2 * Φz) = m * Real.log 2 + m * Real.log Φz := by
      rw [Real.log_mul (by norm_num) hΦpos.ne']; ring
    have hAeq : b ^ 2 * η⁻¹ / 2 = m * (b ^ 2 / (2 * A)) := by
      rw [hAη]; field_simp
    have hz' : Real.log t ≤ m * Real.log 2 + m * Real.log Φz + m * (lam ^ 2 / 2)
        - m * (b ^ 2 / (2 * A)) := by
      have := hz
      rw [mul_sub, mul_add, hmlog2] at this
      simpa [hlam, hb, hΦz, hA] using this
    rw [hpot_eq, hF] at hpot
    nlinarith [hpot, hquad, hz', hAeq]
  have hPpos := orthantProb_pos R hR_pd
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2m]
  have := Real.exp_le_exp.mpr hlogP
  rw [Real.exp_log hPpos, Real.exp_sub, Real.exp_log ht0, ← Real.log_rpow (by norm_num),
    Real.exp_log (by positivity), Real.rpow_natCast, div_le_iff₀ h2m] at this
  exact this
