-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.reflectedBVDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:12.331771+00:00
-- url     : https://prove2.me/submissions/efb6b341-250b-4592-8f02-cf047fa3c3f3

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Topology AvramDividend.Classical
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Filtration NNReal (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P G) (T : LevyKhintchineTriple)
    (hc : L.c = -T.drift) (hσ : L.σ = 0)
    (hν : L.ν = T.levyMeasure.map (fun z => -z))
    (hBV : (∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤)
    (hpos : T.levyMeasure (Iio 0) = 0) :
    L.BoundedVariation ∧
      L.drift = -(T.drift - ∫ z in Ioo (-1 : ℝ) 1, z ∂T.levyMeasure) := by
  let ν := T.levyMeasure
  have hz : ν (Iic 0) = 0 := by
    have hset : Iic (0 : ℝ) = Iio 0 ∪ {0} := by ext z; simp
    rw [hset]
    apply le_antisymm
    · calc
        _ ≤ ν (Iio 0) + ν {0} := measure_union_le _ _
        _ = 0 := by rw [hpos,T.levyMeasure_isLevyMeasure.1,add_zero]
    · exact zero_le
  have hνae : ∀ᵐ z ∂ν, 0 < z := by
    rw [ae_iff]
    have he : {z : ℝ | ¬ 0 < z} = Iic 0 := by ext z; simp
    rw [he,hz]
  have hre : ν.restrict (Ioo (0 : ℝ) 1) = ν.restrict (Ioo (-1 : ℝ) 1) := by
    apply Measure.restrict_congr_set
    filter_upwards [hνae] with z hz
    apply propext
    change (0 < z ∧ z < 1) ↔ (-1 < z ∧ z < 1)
    constructor
    · intro h
      exact ⟨by linarith,h.2⟩
    · intro h
      exact ⟨hz,h.2⟩
  have hpre : (fun z : ℝ => -z) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
    ext z
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  constructor
  · refine ⟨hσ,?_⟩
    rw [hν,setLIntegral_map measurableSet_Ioo (by fun_prop) measurable_neg,hpre,hre]
    simpa only [abs_neg] using hBV
  · unfold SpectrallyNegativeLevy.drift
    have he := setIntegral_map (μ := ν) (g := fun z : ℝ => -z)
      (f := fun z : ℝ => z) (s := Ioo (-1 : ℝ) 0) measurableSet_Ioo
      (measurable_id.aestronglyMeasurable) measurable_neg.aemeasurable
    rw [hc,hν,he,hpre,hre,integral_neg]
    ring
