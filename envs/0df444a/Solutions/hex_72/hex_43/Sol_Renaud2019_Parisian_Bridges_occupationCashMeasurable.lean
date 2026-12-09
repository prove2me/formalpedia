-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationCashMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:52:15.764996+00:00
-- url     : https://prove2.me/submissions/f5e1ef62-fb19-482d-8e10-cd00dd5f7a4a

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Probability.Kernel.MeasurableLIntegral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (hD : IsParisianPolicy L x D) :
    Measurable (fun z : ℝ≥0 × Ω => negativeOccupation (riskProcess L x D) z.1 z.2) ∧
    ∀ (p q : ℝ) (s : Set ℝ), MeasurableSet s →
      Measurable (fun ω : Ω =>
        ∫⁻ t in s, ENNReal.ofReal (Real.exp (-q*t-p*
          (negativeOccupation (riskProcess L x D) t.toNNReal ω).toReal))
          ∂dividendMeasure D ω) := by
  let U := riskProcess L x D
  have hU : Measurable (Function.uncurry U) :=
    (measurable_const.add (chat04_levy_joint_time_state_measurable L)).sub hD.2.1
  let A : Set ((ℝ≥0 × Ω) × ℝ) :=
    {z | 0 < z.2 ∧ z.2 ≤ (z.1.1 : ℝ) ∧ U z.2.toNNReal z.1.2 < 0}
  have hU' : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => U z.2.toNNReal z.1.2) :=
    hU.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd (by fun_prop)).inter
        (measurableSet_lt hU' measurable_const))
  have hF : Measurable (A.indicator (1 : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have he (z : ℝ≥0 × Ω) :
      negativeOccupation U z.1 z.2 =
        ∫⁻ t, A.indicator (1 : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞) (z,t) := by
    let B : Set ℝ := {t | 0 < t ∧ t ≤ (z.1 : ℝ) ∧ U t.toNNReal z.2 < 0}
    have hB : MeasurableSet B := measurable_prodMk_left hA
    change volume B = _
    rw [← lintegral_indicator_one hB]
    rfl
  have hocc : Measurable (fun z : ℝ≥0 × Ω => negativeOccupation U z.1 z.2) := by
    simp_rw [he]
    exact hF.lintegral_prod_right'
  refine ⟨hocc, ?_⟩
  intro p q s hs
  obtain ⟨κ, hκ, hk⟩ := dividendMeasure_global_sfinite_kernel_exists D hD.1
  letI : IsSFiniteKernel κ := hκ
  let w (ω : Ω) (t : ℝ) :=
    ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal))
  have hO : Measurable (fun z : Ω × ℝ => (negativeOccupation U z.2.toNNReal z.1).toReal) :=
    (hocc.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).ennreal_toReal
  have hw : Measurable (Function.uncurry w) :=
    ((((measurable_const.mul measurable_snd).sub (measurable_const.mul hO)).exp).ennreal_ofReal)
  have hm := Measurable.setLIntegral_kernel_prod_right (κ := κ) hw hs
  simpa only [hk, w, U] using hm
