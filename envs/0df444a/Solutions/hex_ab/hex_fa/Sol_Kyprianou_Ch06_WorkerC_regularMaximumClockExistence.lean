-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.regularMaximumClockExistence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:22:56.855131+00:00
-- url     : https://prove2.me/submissions/30b99704-8756-48b5-910a-e61b17deab1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_73.hex_00.Thm_Kyprianou_Ch06_WorkerC1_regularDelayedMeshLocallyUniformLimit
import Theorems.hex_76.hex_0e.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshLimitClockProperties
import Theorems.hex_5e.hex_41.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshLimitRegeneration
import Theorems.hex_39.hex_12.Thm_Kyprianou_Ch06_WorkerC1_regenerativeFlatClockExactSupport
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    ∃ L : NNReal → Omega → NNReal, IsContinuousLocalTimeAtMaximum P F X L := by
  intro hRegular
  obtain ⟨d,c,T,L,hd,hdlim,hcpos,hclim,hT0,hRec,hStop,hNorm,hConv,hNontriv⟩ :=
    WorkerC1.regularDelayedMeshLocallyUniformLimit P F X hX hF hComplete hAdapted hIndependentOfPast hRegular
  obtain ⟨hLA,hPaths⟩ := WorkerC1.greedyMeshLimitClockProperties P F X hX hF hComplete d c T L hd hclim hT0 hRec hStop hConv
  have hPaths' : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ Monotone (fun t => L t w) ∧ L 0 w = 0 := by
    filter_upwards [hPaths] with w hw
    exact ⟨hw.1,hw.2.1,hw.2.2.1⟩
  have hReg := WorkerC1.greedyMeshLimitRegeneration P F X hX hF hComplete hAdapted hIndependentOfPast d c T L hd hclim hT0 hRec hStop hConv hPaths'
  have hSupp := WorkerC1.regenerativeFlatClockExactSupport P F X hX hF hComplete hAdapted L hLA hPaths hNontriv hReg
  refine ⟨L,hF.1,hLA,?_,hNontriv,hReg⟩
  filter_upwards [hPaths',hSupp] with w hw hs
  exact ⟨hw.1,hw.2.1,hw.2.2,hs⟩
