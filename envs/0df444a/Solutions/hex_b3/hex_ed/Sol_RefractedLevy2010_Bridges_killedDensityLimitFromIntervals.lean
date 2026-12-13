-- Prove2me | solution 1 for RefractedLevy2010.Bridges.killedDensityLimitFromIntervals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:16.593511+00:00
-- url     : https://prove2.me/submissions/9be90d77-fdf1-4c4f-82f9-efaba7fe37a6

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3b.hex_3a.Thm_RefractedLevy2010_Bridges_killedIntervalOccupationLimit
import Theorems.hex_ac.hex_d0.Thm_RefractedLevy2010_Bridges_killedOccupationIntervalsDetermineDensity

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : Regular U) (hUn : ∀ n,Regular (Un n)) (hUoc : UniformOnCompacts P Un U)
    (hAtom : ∀ a,NoOccupationAtom P U a)
    (T : Ω → ℝ≥0∞) (Tn : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hTn : ∀ n,Measurable (Tn n))
    (hClock : ∀ᵐ ω ∂P,Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℝ) (fn : ℕ → ℝ → ℝ)
    (hn : ∀ n,HasDensity P (Un n) q (Tn n) (fn n))
    (hLim : ∀ y,Tendsto (fun n => fn n y) atTop (𝓝 (f y)))
    (hB : ∀ (l u : ℝ),∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop, ∀ y∈Icc l u,fn n y≤C) :
    HasDensity P U q T f := by
  have hm := measurable_of_tendsto_metrizable (fun n => (hn n).1) (tendsto_pi_nhds.mpr hLim)
  have hAll : ∀ᵐ y ∂volume, ∀ n,0 ≤ fn n y := ae_all_iff.mpr (fun n => (hn n).2.1)
  have hN : ∀ᵐ y ∂volume,0≤f y := hAll.mono fun y hy => ge_of_tendsto' (hLim y) hy
  apply Bridges.killedOccupationIntervalsDetermineDensity P U hU T hT q hq f hm hN
  intro l u hlu
  have hS := Bridges.killedIntervalOccupationLimit P U hU Un hUn hUoc T Tn hT hTn hClock
    q l u hq (hAtom l) (hAtom u)
  simp_rw [fun n => (hn n).2.2 (Icc l u) measurableSet_Icc] at hS
  obtain ⟨C,hC,hBound⟩ := hB l u
  have H : Tendsto (fun n => ∫⁻ y in Icc l u,ENNReal.ofReal (fn n y)) atTop
      (𝓝 (∫⁻ y in Icc l u,ENNReal.ofReal (f y))) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
    · exact .of_forall fun n => (hn n).1.ennreal_ofReal
    · filter_upwards [hBound] with n hb
      filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with y hy
      exact ENNReal.ofReal_le_ofReal (hb y hy)
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top).ne
    · exact .of_forall fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim y)
  exact tendsto_nhds_unique hS H
