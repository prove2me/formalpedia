-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb68_original_topcap_compensated_cash_excess_ae_dominated_to_zero
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-14T07:56:52.097401+00:00
-- url     : https://prove2.me/submissions/92f7c12a-fc63-4118-8413-9c417d152047
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_41.hex_1f.Thm_AvramDividend_Classical_avram_bvb62_original_all_cap_strict_cash_plus_full_T_terminal_integrable
import Theorems.hex_c1.hex_01.Thm_AvramDividend_Classical_avram_bvb70_original_topcap_compensated_cash_excess_integrable_dominator
import Theorems.hex_b8.hex_e0.Thm_AvramDividend_Classical_avram_bvb67_original_topcap_compensated_positive_physical_residual_ae_vanish
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Set MeasureTheory Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
/- Preserve exact original top-cap negative-jump compensation and
   prepayment terminal. Only the genuine pathwise residual limit remains. -/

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
    (hFinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (hIntensityPositive : 0 < X.ν (Iio (0 : ℝ)))
    (hCapTop : C = ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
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
    let J : ℕ → Ω → ℝ := fun n ω =>
      ∫ p, H n ((p.1, ω), p.2) ∂(NX ω)
    let V : ℕ → Ω → ℝ := fun n ω =>
      ∫ t, ∫ z, H n ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal)
    (∀ n, Integrable (J n) P ∧ Integrable (V n) P ∧
      (∫ ω, J n ω ∂P) = (∫ ω, V n ω ∂P)) →
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    let E : ℕ → Ω → ℝ := fun n ω =>
      max (F n ω - (w x + (J n ω - V n ω))) 0
    (∀ n, AEStronglyMeasurable (E n) P) ∧
    (∃ K : Ω → ℝ, Integrable K P ∧
      (∀ n, ∀ᵐ ω ∂P, ‖E n ω‖ ≤ K ω)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => E n ω) atTop (𝓝 (0 : ℝ))) := by
  classical
  intro δ U H NX J V hComp δ' S F E
  have hFI :=
    avram_bvb62_original_all_cap_strict_cash_plus_full_T_terminal_integrable
      X hBV x C D hD w hw_cont hw_neg q hq T hT
  change ∀ n, Integrable (F n) P at hFI
  have hDom :=
    avram_bvb70_original_topcap_compensated_cash_excess_integrable_dominator
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT
      hFinite hIntensityPositive hCapTop hComp
  change ∃ K : Ω → ℝ, Integrable K P ∧
    ∀ n, ∀ᵐ ω ∂P, ‖E n ω‖ ≤ K ω at hDom
  have hAE :=
    avram_bvb67_original_topcap_compensated_positive_physical_residual_ae_vanish
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT
      hFinite hIntensityPositive hCapTop hComp
  change ∀ᵐ ω ∂P,
    Tendsto (fun n => E n ω) atTop (𝓝 (0 : ℝ)) at hAE
  refine ⟨?_, hDom, hAE⟩
  intro n
  have hFA : AEMeasurable (F n) P :=
    (hFI n).aestronglyMeasurable.aemeasurable
  have hJA : AEMeasurable (J n) P :=
    (hComp n).1.aestronglyMeasurable.aemeasurable
  have hVA : AEMeasurable (V n) P :=
    (hComp n).2.1.aestronglyMeasurable.aemeasurable
  have hS : AEMeasurable
      (fun ω => F n ω - (w x + (J n ω - V n ω))) P :=
    hFA.sub (aemeasurable_const.add (hJA.sub hVA))
  change AEStronglyMeasurable
    (fun ω => max (F n ω - (w x + (J n ω - V n ω))) 0) P
  exact (hS.max aemeasurable_const).aestronglyMeasurable
