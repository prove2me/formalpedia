-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.spectralRepresentativePreservesDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:08.700692+00:00
-- url     : https://prove2.me/submissions/44ad6753-deb0-4fa1-9961-f2968f4dec37

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_3d.hex_23.Thm_Kyprianou_Ch08_StageB_source_result81_allpath_cadlag_version
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_6f.hex_d9.Thm_ProbabilityTheory_IsLevyMeasure_lintegral_min_one_sq_lt_top
import Theorems.hex_4d.hex_8d.Thm_Kyprianou_Ch03_negativeLevyNoPositiveJumpsAEV1
import Theorems.hex_38.hex_d2.Thm_Kyprianou_Ch03_completedNaturalLevyIndistinguishableIncrementsV1
import Theorems.hex_5a.hex_45.Thm_Kyprianou_Ch03_negativeLevyLaplaceFromTripleV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (hLK : ∀ (t : NNReal) (xi : ℝ),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T xi))
    (hNegative : T.levyMeasure (Set.Ici (0 : ℝ)) = 0) :
    ∃ (Y : NNReal → Omega → ℝ)
      (L : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ omega ∂P, ∀ t : NNReal, Y t omega = X t omega) ∧
      L.X = Y ∧ L.ν = T.levyMeasure ∧
      L.σ ^ 2 = (T.gaussianVariance : ℝ) ∧ L.c = T.drift := by
  have hm := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hX
  have hj := Kyprianou.Ch03.negativeLevyNoPositiveJumpsAEV1 P X hX T hLK hNegative
  obtain ⟨Y, he, hy, hz, hc, hjy⟩ :=
    Kyprianou.Ch08.StageB.source_result81_allpath_cadlag_version
      Omega P X hm hX.start_zero hX.cadlag_ae hj
  obtain ⟨ha, hi, hs⟩ :=
    Kyprianou.Ch03.completedNaturalLevyIndistinguishableIncrementsV1 P X hX F hNatural Y he hy
  have hl := Kyprianou.Ch03.negativeLevyLaplaceFromTripleV1 P X hX T hLK hNegative Y he hy
  let L : AvramDividend.Classical.SpectrallyNegativeLevy P F :=
    { X := Y
      c := T.drift
      σ := Real.sqrt (T.gaussianVariance : ℝ)
      ν := T.levyMeasure
      isProbability := inferInstance
      σ_nonneg := Real.sqrt_nonneg _
      ν_Ici := hNegative
      ν_integrable := ProbabilityTheory.IsLevyMeasure.lintegral_min_one_sq_lt_top
        T.levyMeasure_isLevyMeasure
      X_zero := fun w => congrFun hz w
      rightCont := fun w t => (hc w t).1
      leftLim := fun w t _ => (hc w t).2
      noPosJumps := hjy
      adapted := ha
      indepIncrements := hi
      stationaryIncrements := hs
      laplace := hl }
  exact ⟨Y, L, he, rfl, rfl, Real.sq_sqrt (by positivity), rfl⟩
