-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.exactNegativeModel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:14.642909+00:00
-- url     : https://prove2.me/submissions/5b1f2b77-df51-46b8-81ca-68b82a32fb9f

import Theorems.hex_6f.hex_d9.Thm_ProbabilityTheory_IsLevyMeasure_lintegral_min_one_sq_lt_top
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
import Theorems.hex_7e.hex_d6.Thm_Kyprianou_Ch03_snlCommonAllPathRegularizationV1
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_5a.hex_45.Thm_Kyprianou_Ch03_negativeLevyLaplaceFromTripleV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1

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
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hx : ∀ t, Measurable (X t)) (T : LevyKhintchineTriple)
    (hLK : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (hNegative : T.levyMeasure (Ici 0) = 0) :
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      ∃ L : SpectrallyNegativeLevy P G,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = T.drift ∧ L.σ = Real.sqrt (T.gaussianVariance : ℝ) ∧
        L.ν = T.levyMeasure := by
  obtain ⟨G,hG⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P X hx
  obtain ⟨Y,he,hy,h0,hr,hl,hj⟩ :=
    Kyprianou.Ch03.snlCommonAllPathRegularizationV1 P X hX T hLK hNegative
  obtain ⟨ha,hi,hs⟩ :=
    Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P G X hX hG Y he hy
  let L : SpectrallyNegativeLevy P G :=
    { X := Y
      c := T.drift
      σ := Real.sqrt (T.gaussianVariance : ℝ)
      ν := T.levyMeasure
      isProbability := inferInstance
      σ_nonneg := Real.sqrt_nonneg _
      ν_Ici := hNegative
      ν_integrable := ProbabilityTheory.IsLevyMeasure.lintegral_min_one_sq_lt_top
        T.levyMeasure_isLevyMeasure
      X_zero := h0
      rightCont := hr
      leftLim := hl
      noPosJumps := hj
      adapted := ha
      indepIncrements := hi
      stationaryIncrements := hs
      laplace := Kyprianou.Ch03.negativeLevyLaplaceFromTripleV1 P X hX T hLK hNegative Y he hy }
  exact ⟨G,L,he,rfl,rfl,rfl⟩
