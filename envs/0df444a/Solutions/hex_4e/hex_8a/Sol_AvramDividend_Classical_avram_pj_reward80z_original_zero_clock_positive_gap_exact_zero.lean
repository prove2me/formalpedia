-- Prove2me | solution 1 for AvramDividend.Classical.avram_pj_reward80z_original_zero_clock_positive_gap_exact_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T23:55:43.979783+00:00
-- url     : https://prove2.me/submissions/8b62cf75-39a7-40e5-b238-1a1ed8dd641e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_58.hex_18.Thm_AvramDividend_Classical_avram_pj_reward36_finitecap_physical_C2_band_exists
import Theorems.hex_23.hex_e0.Thm_AvramDividend_Classical_avram_pj_workerC_actual_jump_measure_positive_time_ae
import Theorems.hex_d8.hex_3e.Thm_AvramDividend_Classical_avram_pj_workerC_public_stopped_compensation_zero_clock
import Theorems.hex_ef.hex_d7.Thm_AvramDividend_Classical_avram_bva92_original_mapped_compensator_zero_time_supported_real_integral
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : ¬ X.BoundedVariation) (hSigmaZero : X.σ = 0) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hCfinite : C ≠ ⊤) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0) (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal) (hτmeas : Measurable (fun ω => (τ ω : ℝ))) (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (ρ : Ω → ℝ≥0) (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0))) (hρle : ∀ ω, ρ ω ≤ τ ω) (hρzero : ∀ ω, ρ ω = 0) (G : Ω → ℝ) (hGdef : ∀ ω, G ω = (if ρ ω = 0 then w x else Real.exp (-(q * (ρ ω : ℝ))) * w (if (ρ ω : ℝ≥0∞) < ruinTime X x D ω then x + X.X (ρ ω) ω - rightLimit D (ρ ω) ω else riskProcess X x D (ρ ω) ω) + (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (ρ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)) (hGI : Integrable G P) (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) :
    ∀ ε : ℝ, 0 < ε →
      ∃ Cband u v δ η : ℝ,
        0 < u ∧ 0 < δ ∧ δ ≤ 1 ∧ u + δ < v ∧ 0 < η ∧ η < 1 ∧
        v < Cband ∧ v < C.toReal ∧
        ContDiffOn ℝ 2 w (Ioo 0 Cband) ∧
      (let T : ℝ≥0 := (n : ℝ≥0)
      let a : (ℝ≥0 × Ω) → ℝ := fun p =>
        if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
      let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
        (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
      let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        (if Y p.1 ∈ Icc (u + δ) v then
          w (Y p.1 + p.2) - w (Y p.1) else 0) -
        (if -1 < p.2 then
          p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
          else 0)
      let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then
          (1 : ℝ) else 0) * H p
      let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
      let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
        ((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ X.X s ω -
          Function.leftLim (fun t : ℝ≥0 => X.X t ω) s ≠ 0}).map
          (fun s : ℝ≥0 => (s, X.X s ω -
            Function.leftLim (fun t : ℝ≥0 => X.X t ω) s)))
      let μT : Measure ℝ≥0 :=
        ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal
      let J : (Ω → ℝ≥0) → Ω → ℝ := fun ρ ω =>
        (∫ p, (if p.1 ≤ ρ ω then GW ((p.1, ω), p.2) else 0) ∂(NX ω)) -
        (∫ t, ∫ z,
          (if t ≤ ρ ω then GW ((t, ω), z) else 0)
          ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
      let R : ℝ≥0 × Ω → ℝ := fun p =>
        Real.exp (-(q * (p.1 : ℝ))) *
          ((if (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 then (1 : ℝ) else 0) *
            (if Y p ∈ Icc (u + δ) v then
              X.generator w (Y p) - q * w (Y p) else 0))
      let B : (Ω → ℝ≥0) → Ω → ℝ := fun σ ω =>
        ∫ t : ℝ≥0, if t ≤ σ ω then R (t, ω) else 0 ∂μT
      let L : Ω → ℝ := fun ω =>
        (∫ p, (if p.1 ≤ ρ ω ∧ p.2 ∈ Ioo (-1 : ℝ) (-η) then
          Real.exp (-(q * (p.1 : ℝ))) *
            (if Y (p.1, ω) ∈ Icc (u + δ) v then
              deriv w (Y (p.1, ω)) * p.2 else 0) else 0) ∂(NX ω)) -
        (∫ t, ∫ z,
          (if t ≤ ρ ω ∧ z ∈ Ioo (-1 : ℝ) (-η) then
            Real.exp (-(q * (t : ℝ))) *
              (if Y (t, ω) ∈ Icc (u + δ) v then
                deriv w (Y (t, ω)) * z else 0) else 0)
          ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
      let U : Ω → ℝ := fun ω => w x + (J ρ ω + B ρ ω + L ω)
      (∫ ω, max (0 : ℝ) (G ω - U ω) ∂P) ≤ ε / 2) := by
  intro ε hε
  obtain ⟨Cband, u, v, δ, hu, hδ, hδone, huv, hv, hvCap, hwband⟩ :=
    AvramDividend.Classical.avram_pj_reward36_finitecap_physical_C2_band_exists
      C hC hCfinite w hw_smooth
  let eta : ℝ := 1 / 2
  refine ⟨Cband, u, v, δ, eta, hu, hδ, hδone, huv,
    by norm_num, by norm_num, hv, hvCap, hwband, ?_⟩
  intro T a Y H HS GW NX μT J R B L U
  have hNXpos : forall omega, ∀ᵐ p ∂(NX omega), p.1 ≠ 0 := by
    intro omega
    exact AvramDividend.Classical.avram_pj_workerC_actual_jump_measure_positive_time_ae X omega
  have hJzero : ∀ ω, J ρ ω = 0 := by
    intro ω; exact avram_pj_workerC_public_stopped_compensation_zero_clock
      NX hNXpos (X.ν.restrict (Iio (0 : ℝ))) T ρ
      (fun t ω z => GW ((t, ω), z)) ω (hρzero ω)
  have hBzero : ∀ ω, B ρ ω = 0 := by
    intro ω; apply avram_bva92_original_mapped_compensator_zero_time_supported_real_integral
    intro t ht
    have hpos : 0 < t := pos_iff_ne_zero.mpr ht; simp [hρzero ω, not_le.mpr hpos]
  have hLzero : ∀ ω, L ω = 0 := by
    intro ω; have h := avram_pj_workerC_public_stopped_compensation_zero_clock
      NX hNXpos (X.ν.restrict (Iio (0 : ℝ))) T ρ
      (fun t ω z => if z ∈ Ioo (-1 : ℝ) (-eta) then
        Real.exp (-(q * (t : ℝ))) *
          (if Y (t, ω) ∈ Icc (u + δ) v then
            deriv w (Y (t, ω)) * z else 0) else 0) ω (hρzero ω)
    simpa only [L, ite_and, and_assoc, and_comm, and_left_comm] using h
  have hUzero : ∀ ω, U ω = w x := by
    intro ω; simp [U, hJzero ω, hBzero ω, hLzero ω]
  have hGzero : ∀ ω, G ω = w x := by
    intro ω; simp [hGdef ω, hρzero ω]
  have hZero : (fun omega => max (0 : ℝ) (G omega - U omega)) =
      (fun _ => (0 : ℝ)) := by
    funext omega
    simp [hGzero omega, hUzero omega]
  rw [hZero]
  simp <;> positivity
