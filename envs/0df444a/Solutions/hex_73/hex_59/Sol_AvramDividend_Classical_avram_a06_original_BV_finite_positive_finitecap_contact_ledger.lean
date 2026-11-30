-- Prove2me | solution 1 for AvramDividend.Classical.avram_a06_original_BV_finite_positive_finitecap_contact_ledger
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T21:41:31.615305+00:00
-- url     : https://prove2.me/submissions/5246cc8a-83a4-4f8c-8e38-a4645a246570
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_cf.hex_b0.Thm_AvramDividend_Classical_avram_a06_original_BV_finitecap_finiteactivity_signed_cash_F_minus_B_L1
import Theorems.hex_f7.hex_30.Thm_AvramDividend_Classical_avram_a06_original_BV_finite_positive_finitecap_signed_expected_gap
import Theorems.hex_a5.hex_f5.Thm_AvramDividend_Classical_avram_a06_centered_L1_expected_budget_to_positive_error
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw_cont :
    ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y
    - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) <
    ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (T :
    ℝ) (hT : 0 < T) (u : ℕ → ℕ → ℝ≥0) (hgrid : ∀ n, u n 0 = 0 ∧ ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2))) (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1)) (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) (B : ℕ → Ω → ℝ)
    (hB : ∀ n ω,
        let Z : ℕ → ℝ := fun i => Function.leftLim (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
        B n ω =
          (∑ i ∈ Finset.range (n + 1), if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u n i : ℝ))) * (X.generator w (Z i) - q * w (Z i)) * ((u n (i + 1) : ℝ) - (u n i : ℝ)) else 0) +
          (let J : ℝ≥0 → ℝ := fun t => ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
              Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω else 0
           let R : ℝ≥0 → ℝ := fun t => ((t : ℝ) * X.drift - X.X t ω) - J t
           ∑ i ∈ Finset.range (n + 1), (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
             Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i) else 0) * (R (u n i) - R (u n (i + 1)))))
    (hFinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (hPositive : 0 < X.ν (Iio (0 : ℝ)))
    (hCapFinite : C ≠ ⊤)
    :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    let G : ℕ → ℕ → Ω → ℝ := fun n k ω =>
      if ∀ i < n + 1,
        (0 < Function.leftLim
          (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i) ∧
          ENNReal.ofReal (Function.leftLim
          (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i)) < C) →
        Function.leftLim
          (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i)
            ∈ Icc (0 : ℝ) ((k : ℝ) + 1) then (0 : ℝ)
        else |X.drift| * (S : ℝ) +
          |(S : ℝ) * X.drift - X.X S ω|
    ∀ κ : ℕ → ℕ, StrictMono κ → (∀ n, n ≤ κ n) →
    ∃ M Contact : ℕ → Ω → ℝ,
      (∀ n, Integrable (M n) P ∧ (∫ ω, M n ω ∂P) = 0) ∧
      (∀ n, AEStronglyMeasurable
        (fun ω => max (F n ω - (w x + (M n ω + B n ω))) 0) P) ∧
      (∀ n, Integrable (fun ω => max (Contact n ω) 0) P) ∧
      Tendsto (fun n => ∫ ω, max (Contact n ω) 0 ∂P)
        atTop (𝓝 (0 : ℝ)) ∧
      (∀ n, ∀ᵐ ω ∂P,
        F n ω ≤ w x + (M n ω + B n ω) +
          ((n : ℝ) + 1) * max (G n (κ n) ω) 0 +
          max (Contact n ω) 0)  := by
  dsimp only
  let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
  let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
  let F : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
    (if (S : ℝ≥0∞) < ruinTime X x D ω then Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
  let G : ℕ → ℕ → Ω → ℝ := fun n k ω =>
    if ∀ i < n + 1,
      (0 < Function.leftLim (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i) ∧
       ENNReal.ofReal (Function.leftLim (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i)) < C) →
        Function.leftLim (fun r : ℝ≥0 => x + X.X r ω - rightLimit D r ω) (u n i) ∈ Icc (0 : ℝ) ((k : ℝ) + 1)
    then (0 : ℝ) else |X.drift| * (S : ℝ) + |(S : ℝ) * X.drift - X.X S ω|
  have hYInt := avram_a06_original_BV_finitecap_finiteactivity_signed_cash_F_minus_B_L1
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
    x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hCapFinite hFinite
  have hGap := avram_a06_original_BV_finite_positive_finitecap_signed_expected_gap
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
    x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hFinite hPositive hCapFinite
  letI : IsProbabilityMeasure P := X.isProbability
  let Y : ℕ → Ω → ℝ := fun n ω => F n ω - B n ω
  have hInt (n : ℕ) : Integrable (Y n) P := by simpa only [Y, F] using hYInt n
  have hMean : Tendsto (fun n => max ((∫ ω, Y n ω ∂P) - w x) 0) atTop (nhds (0 : ℝ)) := by simpa only [Y, F] using hGap
  obtain ⟨M, Contact, hMI, hMeas, hCI, hCLimit, hCash⟩ :=
    avram_a06_centered_L1_expected_budget_to_positive_error Y (w x) hInt hMean
  intro κ hκ hAbove
  refine ⟨M, Contact, hMI, ?_, hCI, hCLimit, ?_⟩
  · intro n
    have hEqual : (fun ω => max (F n ω - (w x + (M n ω + B n ω))) 0) = (fun ω => max (Y n ω - (w x + M n ω)) 0) := by
      funext ω
      have hAlg : F n ω - (w x + (M n ω + B n ω)) = (F n ω - B n ω) - (w x + M n ω) := by ring
      simpa only [Y, hAlg]
    rw [hEqual]
    exact hMeas n
  · intro n
    filter_upwards [hCash n] with ω h
    have hBound : F n ω ≤ w x + (M n ω + B n ω) + max (Contact n ω) 0 := by
      dsimp only [Y] at h; linarith
    have hExtra : 0 ≤ ((n : ℝ) + 1) * max (G n (κ n) ω) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
