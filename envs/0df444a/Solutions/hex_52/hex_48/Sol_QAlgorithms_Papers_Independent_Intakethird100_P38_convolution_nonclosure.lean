-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P38.convolution_nonclosure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T07:43:28.456985+00:00
-- url     : https://prove2.me/submissions/19c8be44-3d03-469c-98f3-a2289ff39e09

import Definitions.hex_7d.hex_bf.Def_QAlgorithms_Papers_Independent_Intakethird100_P38

noncomputable section

open QAlgorithms.Papers.Independent.Intakethird100.P38

open MeasureTheory Filter

open scoped Topology ComplexConjugate ENNReal

theorem solution :
    InC (volume : Measure (SpectralDomain 1)) ∧
      ¬ InC (measureConvolution (volume : Measure (SpectralDomain 1)) volume) := by
  constructor
  · refine ⟨inferInstance, 1, ?_⟩
    have hint : Integrable (fun x : SpectralDomain 1 => (1 + ‖x‖) ^ (-(2:ℝ))) volume :=
      integrable_one_add_norm (by simp)
    have h2 : Integrable (fun x : SpectralDomain 1 => 2 * (1 + ‖x‖) ^ (-(2:ℝ))) volume := hint.const_mul 2
    have hmeas : Measurable (fun u : SpectralDomain 1 => decayWeight 1 u) := by
      unfold decayWeight; fun_prop
    unfold weightedMass
    have : ∫⁻ u : SpectralDomain 1, ENNReal.ofReal (decayWeight 1 u) ∂volume
        ≤ ∫⁻ u : SpectralDomain 1, ENNReal.ofReal (2 * (1 + ‖u‖) ^ (-(2:ℝ))) ∂volume := by
      apply lintegral_mono
      intro u
      apply ENNReal.ofReal_le_ofReal
      unfold decayWeight
      have h0 : (0:ℝ) < 1 + ‖u‖ := by positivity
      rw [Real.rpow_neg h0.le, Real.rpow_two]
      rw [pow_one, div_le_iff₀ (by positivity)]
      have : 2 * ((1 + ‖u‖) ^ 2)⁻¹ * (1 + ‖u‖ ^ 2) = 2 * (1 + ‖u‖ ^ 2) / (1 + ‖u‖) ^ 2 := by
        field_simp
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖u‖ - 1)]
    refine lt_of_le_of_lt this ?_
    exact h2.lintegral_lt_top
  · rintro ⟨_, p, hp⟩
    apply hp.ne
    unfold weightedMass measureConvolution
    have hm : Measurable (fun uv : SpectralDomain 1 × SpectralDomain 1 => uv.1 + uv.2) := by fun_prop
    have hw : Measurable (fun u : SpectralDomain 1 => ENNReal.ofReal (decayWeight p u)) := by
      unfold decayWeight; fun_prop
    rw [lintegral_map hw hm]
    have hm2 : Measurable (fun uv : SpectralDomain 1 × SpectralDomain 1 => ENNReal.ofReal (decayWeight p (uv.1 + uv.2))) := hw.comp hm
    rw [lintegral_prod _ hm2.aemeasurable]
    have hc : ∀ v : SpectralDomain 1,
        ∫⁻ u : SpectralDomain 1, ENNReal.ofReal (decayWeight p (v + u)) ∂volume
          = ∫⁻ u : SpectralDomain 1, ENNReal.ofReal (decayWeight p u) ∂volume := fun v =>
      lintegral_add_left_eq_self (fun u => ENNReal.ofReal (decayWeight p u)) v
    simp only [hc]
    rw [lintegral_const]
    have hpos : ∫⁻ u : SpectralDomain 1, ENNReal.ofReal (decayWeight p u) ∂volume ≠ 0 := by
      intro h
      rw [lintegral_eq_zero_iff hw] at h
      have : ∀ᵐ u : SpectralDomain 1 ∂volume, False := by
        filter_upwards [h] with u hu
        have : 0 < decayWeight p u := by unfold decayWeight; positivity
        simp [ENNReal.ofReal_eq_zero] at hu
        linarith
      have h0 := (ae_iff.mp this)
      simp at h0
    have : (volume : Measure (SpectralDomain 1)) Set.univ = ⊤ := by
      exact measure_univ_of_isAddLeftInvariant (volume : Measure (SpectralDomain 1))
    rw [this]
    simp [hpos]

