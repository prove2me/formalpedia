-- Prove2me | solution 1 for Mata2024.Bridges.baseLevyJointVersionAtExpClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:18.541253+00:00
-- url     : https://prove2.me/submissions/3dbb2c81-ddc0-4e65-9c0e-8d2897e407eb

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_cf.hex_82.Thm_Mata2024_Bridges_baseLevyNotCompoundPoisson
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q : ℝ) (hq : 0<q) :
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) ∧
      ∀ a : ℝ,∀ᵐ ω ∂P, ∀ᵐ t ∂expMeasure q,V (ω,t)≠a := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let μ := expMeasure q
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hq
  have hn := Mata2024.Bridges.baseLevyNotCompoundPoisson M hM
  have habs : μ ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hp := (Mata2024.Bridges.exponentialRealSurvival q hq).2
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  refine ⟨V,hmV,hV,fun a => ?_⟩
  have H := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P M.X
    (Noba2021.Bridges.realLevyLawAdapter N) hn a
  have H₀ : ∀ᵐ t ∂(volume : Measure ℝ), 0<t → P {ω | M.X t.toNNReal ω=a}=0 :=
    (ae_restrict_iff' measurableSet_Ioi).mp H
  have hL : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P,V (ω,t)≠a := by
    filter_upwards [habs.ae_le H₀,hp] with t h ht
    have H₁ : ∀ᵐ ω ∂P,M.X t.toNNReal ω≠a := measure_eq_zero_iff_ae_notMem.mp (h ht)
    filter_upwards [H₁,hV] with ω ho hV
    rw [hV t]
    exact ho
  have hm : MeasurableSet {z : Ω×ℝ | V z≠a} :=
    (measurableSet_eq_fun hmV measurable_const).compl
  exact (Measure.ae_ae_comm hm).mpr hL
