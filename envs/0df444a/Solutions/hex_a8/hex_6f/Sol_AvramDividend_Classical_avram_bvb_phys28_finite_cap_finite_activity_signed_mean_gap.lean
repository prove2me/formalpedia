-- Prove2me | solution 1 for AvramDividend.Classical.avram_bvb_phys28_finite_cap_finite_activity_signed_mean_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T12:05:31.991118+00:00
-- url     : https://prove2.me/submissions/06343aa8-ecac-4223-8318-b09dff74d817
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0f.hex_bd.Thm_AvramDividend_Classical_avram_bv_phys26_original_finite_activity_exact_B_integrable
import Theorems.hex_60.hex_5f.Thm_AvramDividend_Classical_avram_p3_grid4_original_cash_prefix_positive_F_and_fatou
import Theorems.hex_1b.hex_35.Thm_AvramDividend_Classical_avram_a19_uniform_delta_profile
import Theorems.hex_28.hex_6c.Thm_AvramDividend_Classical_avram_p3_comp8_centred_pathwise_budget_expected_gap_bound
import Theorems.hex_2a.hex_c1.Thm_AvramDividend_Classical_avram_bvb_phys33_original_source_zero_and_ruin_compensated
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
/-- The original compensated negative-jump source controls the actual stopped dividend cash. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (B : ℕ → Ω → ℝ)
    (hB : ∀ n ω,
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      B n ω =
        (∑ i ∈ Finset.range (n + 1),
          if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
              0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u n i : ℝ))) *
              (X.generator w (Z i) - q * w (Z i)) *
              ((u n (i + 1) : ℝ) - (u n i : ℝ))
          else 0) +
        (let J : ℝ≥0 → ℝ := fun t =>
          ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
         let R : ℝ≥0 → ℝ := fun t =>
           ((t : ℝ) * X.drift - X.X t ω) - J t
         ∑ i ∈ Finset.range (n + 1),
           (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
               0 < Z i ∧ ENNReal.ofReal (Z i) < C then
             Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
           else 0) * (R (u n i) - R (u n (i + 1)))))
    (hAllB : ∀ᵐ ω ∂P, ∀ n : ℕ, B n ω ≤ 0)
    (hPre : ∀ᵐ ω ∂P, ∀ n i,
      Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω)
        (u n (i + 1)) =
      riskProcess X x D (u n (i + 1)) ω)
    (hFinite : C ≠ ⊤)
    (hActivity : X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    Tendsto (fun n => max
      ((∫ ω, F n ω ∂P) - ((∫ ω, B n ω ∂P) + w x)) 0)
      atTop (𝓝 (0 : ℝ)) := by
  dsimp only
  letI : IsProbabilityMeasure P := X.isProbability
  let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
  let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
  let F : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
    (if (S : ℝ≥0∞) < ruinTime X x D ω then
      Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
  let U : ℝ≥0 → Ω → ℝ := fun t ω => Function.leftLim
    (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
  let H : ℕ → (ℝ≥0 × Ω) × ℝ → ℝ := fun n p =>
    if 0 < p.1.1 ∧ (p.1.1 : ℝ) < T - δ n ∧
       (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 ∧
       0 ≤ U p.1.1 p.1.2 ∧ ENNReal.ofReal (U p.1.1 p.1.2) ≤ C ∧ p.2 < 0 then
      Real.exp (-(q * (p.1.1 : ℝ))) *
        (w (U p.1.1 p.1.2 + p.2) - w (U p.1.1 p.1.2)) else 0
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω -
      Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
      (fun t : ℝ≥0 => (t, X.X t ω -
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
  let M : ℕ → Ω → ℝ := fun n ω =>
    (∫ p, H n ((p.1, ω), p.2) ∂(NX ω)) -
      (∫ t, ∫ z, H n ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal))
  let E : ℕ → Ω → ℝ := fun n ω => F n ω - (w x + (M n ω + B n ω))
  have hBI := avram_bv_phys26_original_finite_activity_exact_B_integrable
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad x hx hxc
    D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hFinite hActivity
  have hDelta := avram_a19_uniform_delta_profile T hT
  dsimp only at hDelta
  obtain ⟨hδpos, hδle, hδanti, hδzero⟩ := hDelta
  have hPay := avram_p3_grid4_original_cash_prefix_positive_F_and_fatou
    X hBV x C D hD w hw_cont hw_neg q (le_of_lt hq) T hT hw_nonneg δ
    hδpos hδle hδanti hδzero
  dsimp only at hPay
  have hFI : ∀ n, Integrable (F n) P := fun n => (hPay.1 n).2.1
  have hPhysical := avram_bvb_phys33_original_source_zero_and_ruin_compensated
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad x hx hxc
    D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hAllB hPre hFinite hActivity
  dsimp only at hPhysical
  obtain ⟨hMI, hEI, hEzero⟩ := hPhysical
  let g : ℕ → ℝ := fun n =>
    max ((∫ ω, F n ω ∂P) - ((∫ ω, B n ω ∂P) + w x)) 0
  have hBound (n : ℕ) : g n ≤ ∫ ω, max (E n ω) 0 ∂P := by
    have hBudget : ∀ᵐ ω ∂P,
        F n ω ≤ w x + (M n ω + B n ω) + max (E n ω) 0 := by
      filter_upwards [] with ω
      dsimp [E]
      linarith [le_max_left (F n ω - (w x + (M n ω + B n ω))) (0 : ℝ)]
    have h := avram_p3_comp8_centred_pathwise_budget_expected_gap_bound
      P (F n) (B n) (M n) (E n) (w x) (hFI n) (hBI n)
      (hMI n).1 (hMI n).2 (hEI n) hBudget
    have heq : (∫ ω, F n ω ∂P) - ((∫ ω, B n ω ∂P) + w x) =
        (∫ ω, F n ω ∂P) - w x - (∫ ω, B n ω ∂P) := by ring
    simpa only [g, heq] using h
  have hGzero : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero
    · exact fun n => le_max_right _ _
    · exact hBound
    · exact hEzero
  exact hGzero
