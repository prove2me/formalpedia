-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedClockLevelExpectationLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:01:05.366064+00:00
-- url     : https://prove2.me/submissions/c516937e-9422-4ef5-bd3e-768d03222060

import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
import Theorems.hex_da.hex_8c.Thm_Noba2018_Periodic_Bridges_discountedKilledClockMassModel
import Theorems.hex_46.hex_64.Thm_Noba2018_Periodic_Bridges_killedClockIncrementUniformLimit
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    let B (r y : ℝ) := ∫ w, y+X w ∂M r y
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc a b, |B r y-y| < ε) ∧
      ∀ y ≥ 0, Tendsto (fun r => B r y) atTop (𝓝 y) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  let B (r y : ℝ) := ∫ w, y+X w ∂M r y
  obtain ⟨_,hτ,_⟩ := Noba2018.Periodic.Bridges.killedClockMeasurableSupport L q
  obtain ⟨hMon,hpos,_⟩ := Noba2018.Periodic.Bridges.killedSurvivalGeometry L
  have H (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc a b, |B r y-y| < ε := by
    intro ε hε
    have hb : 0 ≤ b := ha.le.trans hab
    obtain ⟨hMass,_,hD⟩ := Noba2018.Periodic.Bridges.discountedKilledClockMassModel P
      τ hτ hMon q a hq.le (Eventually.of_forall (fun w => hpos w a ha))
    have hInc := Noba2018.Periodic.Bridges.killedClockIncrementUniformLimit L q b hq hb
    let δ := ε/2/(b+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [eventually_gt_atTop (0:ℝ),hInc (ε/2) (half_pos hε),hD δ hδ]
      with r hr hIr hR
    intro y hy
    have hy0 : 0 ≤ y := ha.le.trans hy.1
    obtain ⟨hI,hSmall⟩ := hIr y ⟨hy0,hy.2⟩
    letI : IsFiniteMeasure (M r y) := ⟨(hMass r hr y).trans_lt ENNReal.one_lt_top⟩
    have hEq : B r y-y = (M r y).real univ*y-y+(∫ w, X w ∂M r y) := by
      unfold B
      have hh : (∫ w, (y+X w) ∂M r y) = (∫ _ : Ω × ℝ, y ∂M r y)+(∫ w, X w ∂M r y) :=
        integral_add (integrable_const y) hI
      rw [hh,integral_const,smul_eq_mul]
      ring
    rw [hEq,show (M r y).real univ*y-y = ((M r y).real univ-1)*y by ring]
    refine (abs_add_le _ _).trans_lt ?_
    have hY : |((M r y).real univ-1)*y| ≤ ε/2 := by
      rw [abs_mul,abs_of_nonneg hy0]
      refine (mul_le_mul (hR y hy.1).le hy.2 hy0 hδ.le).trans ?_
      dsimp [δ]
      have hB : 0 < b+1 := by linarith
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hB).mpr (by nlinarith [half_pos hε])
    linarith
  refine ⟨H,?_⟩
  intro y hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hh : y = 0
  · subst y
    filter_upwards [(Noba2018.Periodic.Bridges.killedClockIncrementUniformLimit L q 0 hq le_rfl) ε hε]
      with r hr
    simpa [B,Real.dist_eq] using (hr 0 ⟨le_rfl,le_rfl⟩).2
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hh)
    filter_upwards [H y y hy' le_rfl ε hε] with r hr
    simpa only [Real.dist_eq] using hr y ⟨le_rfl,le_rfl⟩
