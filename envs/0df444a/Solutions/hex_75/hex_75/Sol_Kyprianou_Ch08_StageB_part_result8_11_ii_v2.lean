-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_result8_11_ii_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:23.057+00:00
-- url     : https://prove2.me/submissions/e16ea357-24c9-482d-80fd-43d155f2e6f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_b9.hex_4d.Thm_Kyprianou_Ch08_StageB_part_result8_11_ii_v2_guard_zscale_ne_zero
import Theorems.hex_b7.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceInfimumReflectedPotentialPositiveDiscountV1
import Theorems.hex_af.hex_59.Thm_Kyprianou_Ch08_StageB_infimumReflectedOccupationTimeSectionsMeasurableV1
import Theorems.hex_81.hex_e2.Thm_Kyprianou_Ch08_StageB_infimumReflectedDensityZeroDiscountBoundsV1
import Theorems.hex_64.hex_b2.Thm_Kyprianou_Ch08_StageB_occupationDensityZeroDiscountByConvergenceV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : result8_11_ii := by
  intro Ω _ P _ D ψ W hψ hW q x a hq ha hx hxa
  refine ⟨part_result8_11_ii_v2_guard_zscale_ne_zero Ω P D ψ W hψ hW q x a hq ha hx hxa, ?_⟩
  let G (r : ℝ) (y : ℝ) := ENNReal.ofReal
    (W r (a-y) * Zscale r (W r) x / Zscale r (W r) a - W r (x-y))
  let ν : Measure ℝ := volume.restrict (Ico 0 a)
  refine ⟨ν.withDensity (G q), ?_, rfl⟩
  rcases eq_or_lt_of_le hq with rfl | hp
  · refine ⟨le_rfl, hx, hxa.le, ha, ?_⟩
    intro B hB
    let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let f : ℝ≥0 → ℝ≥0∞ := fun t => P {ω | (t : WithTop ℝ≥0) <
      reflectedInfExit D.X x a ω ∧ reflectAtInf D.X x t ω ∈ B}
    let μ : Measure ℝ := ν.restrict B
    have hν : ν Set.univ < ⊤ := by
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    letI : IsFiniteMeasure ν := ⟨hν⟩
    haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (ν.restrict B))
    have hf : Measurable f :=
      infimumReflectedOccupationTimeSectionsMeasurableV1 P D.X D.levy x a hx ha B hB
    obtain ⟨M, hM, hMeas, hDom, hLim⟩ :=
      infimumReflectedDensityZeroDiscountBoundsV1 ψ W hW x a hx ha
    have hξ : ∀ᵐ y ∂μ, y ∈ Ico (0 : ℝ) a := by
      have h : ∀ᵐ y ∂ν, y ∈ Ico (0 : ℝ) a := ae_restrict_mem measurableSet_Ico
      exact h.filter_mono (ae_mono (Measure.restrict_le_self (s := B)))
    have hAE (n : ℕ) : G (d n) ≤ᵐ[μ] fun _ => ENNReal.ofReal M :=
      hξ.mono (fun y hy => hDom n y hy)
    have hLim' : ∀ᵐ y ∂μ, Tendsto (fun n => G (d n) y) atTop (𝓝 (G 0 y)) := by
      apply Eventually.of_forall
      intro y
      simpa only [G, Zscale, zero_mul, add_zero, mul_one, div_one] using hLim y
    have he (n : ℕ) : (∫⁻ t, ENNReal.ofReal (Real.exp (-d n * (t : ℝ))) * f t
        ∂positiveTimeLebesgue) = ∫⁻ y, G (d n) y ∂μ := by
      have hp : 0 < d n := by dsimp [d]; positivity
      have h := (sourceInfimumReflectedPotentialPositiveDiscountV1 Ω P D ψ W hψ hW
        (d n) x a hp ha hx hxa).2.2.2.2 B hB
      rw [withDensity_apply _ hB] at h
      exact h.symm
    have h := occupationDensityZeroDiscountByConvergenceV1 μ positiveTimeLebesgue f
      hf.aemeasurable (fun n => G (d n)) (G 0) (fun n => (hMeas n).aemeasurable)
      (ENNReal.ofReal M) ENNReal.ofReal_ne_top hAE hLim' he
    rw [withDensity_apply _ hB]
    simpa only [G, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] using h.symm
  · exact sourceInfimumReflectedPotentialPositiveDiscountV1 Ω P D ψ W hψ hW q x a hp ha hx hxa
