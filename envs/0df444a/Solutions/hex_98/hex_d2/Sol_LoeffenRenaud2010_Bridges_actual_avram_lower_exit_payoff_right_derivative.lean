-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_lower_exit_payoff_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:54:08.802578+00:00
-- url     : https://prove2.me/submissions/27b39a86-9dc6-49aa-91dd-58ed4847be71

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (hτ : Measurable (fun w => (Kyprianou.Ch08.tauMinus X.X (-x) w : ℝ≥0∞)))
    (hneg : ∀ w (t : ℝ≥0), Kyprianou.Ch08.tauMinus X.X (-x) w = (t : ℝ≥0∞) →
      x + X.X t w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x w ∂P)
      (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P)
      (Ici 0) 0 := by
  letI : IsProbabilityMeasure P := X.isProbability
  let T (w : Ω) : ℝ≥0∞ := Kyprianou.Ch08.tauMinus X.X (-x) w
  let Y (w : Ω) : ℝ := if T w = ⊤ then 0 else x + X.X (T w).toNNReal w
  let a (w : Ω) : ℝ := if T w = ⊤ then 0 else Real.exp (-q * (T w).toReal)
  have ht : Measurable (fun w => (T w).toNNReal) := ENNReal.measurable_toNNReal.comp hτ
  have he : MeasurableSet {w | T w = ⊤} := hτ (measurableSet_singleton _)
  have hY : Measurable Y := Measurable.ite he measurable_const
    ((hX.comp (ht.prodMk measurable_id)).const_add x)
  have ha : Measurable a := Measurable.ite he measurable_const
    (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hτ).const_mul (-q)))
  have hb (w : Ω) : Y w ≤ 0 := by
    change (if T w = ⊤ then 0 else x + X.X (T w).toNNReal w) ≤ 0
    cases H : T w using ENNReal.recTopCoe with
    | top => simp
    | coe t => simpa using hneg w t H
  have hu (w : Ω) : a w ∈ Icc 0 1 := by
    by_cases H : T w = ⊤
    · simp [a,H]
    · refine ⟨by simp [a,H,Real.exp_nonneg],?_⟩
      simp only [a,H,if_false,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg
  have hr (w : Ω) : ruinTime X x (fun _ _ => 0) w = T w :=
    LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock X x hx w
  have hR (t : ℝ≥0) (w : Ω) : rightLimit (fun (_ : ℝ≥0) (_ : Ω) => 0) t w = 0 := by
    letI : Nonempty (Ioi t) := ⟨⟨t + 1, by simp⟩⟩
    simp [rightLimit]
  have hD : LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) =
      fun w => a w * Y w := by
    funext w
    unfold LoeffenRenaud2010.discountedTerminal LoeffenRenaud2010.terminalSurplus
    rw [hr w]
    by_cases H : T w = ⊤ <;> simp [H,a,Y,hR]
  have hA (θ : ℝ) : Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x =
      fun w => a w * Real.exp (θ * Y w) := by
    funext w
    unfold Kyprianou.Ch08.StageB.downEsscherPayoff
    change (match T w with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * (X.X t w + x))) = _
    cases H : T w using ENNReal.recTopCoe with
    | top => simp [a,Y,H]; rfl
    | coe t => simp [a,Y,H,Real.exp_add,add_comm]
  simp_rw [hA, hD]
  exact LoeffenRenaud2010.Bridges.weighted_nonpositive_laplace_right_derivative P Y a hY ha
    (ae_of_all _ hb) (ae_of_all _ hu) (hD ▸ hI)
