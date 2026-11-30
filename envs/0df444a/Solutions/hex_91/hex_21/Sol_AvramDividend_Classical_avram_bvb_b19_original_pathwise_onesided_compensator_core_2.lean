-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb_b19_original_pathwise_onesided_compensator_core
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T16:29:18.88863+00:00
-- url     : https://prove2.me/submissions/dd3ba6bc-29e0-424e-b867-ee1749d11b7d

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_2d.hex_49.Thm_AvramDividend_Classical_avram_bva19_original_zero_rate_pathwise_onesided_compensator
import Theorems.hex_d5.hex_d4.Thm_AvramDividend_Classical_avram_bva19_original_finite_mark_kernel_uniform_continuous
import Theorems.hex_ef.hex_ba.Thm_AvramDividend_Classical_avram_bva19_later_ruin_given_uniform_negative_mark_kernel
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (hFinite : C ≠ ⊤)
    (hActivity : X.ν (Iio (0 : ℝ)) < ⊤) (ω : Ω) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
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
    let K : ℕ → Ω → ℝ := fun n ω =>
      (∫ t, ∫ z, H n ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal))
    let J : ℕ → Ω → ℝ := fun n ω =>
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      ∑ i ∈ Finset.range (n + 1),
        if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
            0 < Z i ∧ ENNReal.ofReal (Z i) < C then
          (∫ z in Iio (0 : ℝ), Real.exp (-(q * (u n i : ℝ))) *
            (w (Z i + z) - w (Z i)) ∂X.ν) *
            ((u n (i + 1) : ℝ) - (u n i : ℝ))
        else 0
    (∀ t : ℝ≥0, t ≤ S → X.X t ω = (t : ℝ) * X.drift) →
      (NX ω) (Ioc (0 : ℝ≥0) S ×ˢ Iio (0 : ℝ)) = 0 →
      Tendsto (fun n => if ruinTime X x D ω = 0 then 0 else
        max (K n ω - J n ω) 0) atTop (𝓝 0) := by
  intro δ S U H NX K J hSource hMarks
  by_cases hZero : X.ν (Iio (0 : ℝ)) = 0
  · exact
      (avram_bva19_original_zero_rate_pathwise_onesided_compensator
        X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_grad
        x hx hxc D hD T hT u hgrid hmono huniform hFinite hActivity
        hZero ω) hSource hMarks
  · have hPositive : 0 < X.ν (Iio (0 : ℝ)) :=
      lt_of_le_of_ne bot_le (Ne.symm hZero)
    by_cases hRuin : ruinTime X x D ω = 0
    · simpa [hRuin] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
    · have hUniform : ∀ s : Set ℝ, IsCompact s →
          s ⊆ {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b ≤ C} →
          UniformContinuousOn
            (fun b : ℝ => ∫ z in Iio (0 : ℝ), w (b + z) - w b ∂X.ν) s := by
        intro s hs hsub
        exact avram_bva19_original_finite_mark_kernel_uniform_continuous
          X hX hBV C hFinite w hw_cont hw_neg hActivity s hs hsub
      exact
        (avram_bva19_later_ruin_given_uniform_negative_mark_kernel
          X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_grad
          x hx hxc D hD T hT u hgrid hmono huniform hFinite hActivity
          hPositive hUniform ω hRuin) hSource hMarks
