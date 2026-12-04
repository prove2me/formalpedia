-- Prove2me | solution 1 for markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:43:33.027948+00:00
-- url     : https://prove2.me/submissions/f8a5d25a-d53b-48d3-8ab6-1ef452cce4dc

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_10.hex_d4.Thm_positiveInitialMarkMakesActualLadderStartAtZeroV1
import Theorems.hex_e9.hex_8c.Thm_finiteInverseAllLabelsLadderIsCadlagMonotoneV1
import Theorems.hex_05.hex_f0.Thm_portableMarkedFiniteLadderJointIncrementsV1
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hM : IsIndependentlyMarkedMaximumClock P X L)
    (hfin : ∀ᵐ w ∂P, ∀ s : NNReal, inverseLocalTime L s w ≠ ⊤) :
    IsBivariateSubordinator P (fun r w => ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)) := by
  classical
  let Y (r : NNReal) (w : Omega) := ((inverseLocalTime L r w).untopD 0,
    (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  let S (r : NNReal) : Set Omega := {w | inverseLocalTime L r w ≠ ⊤}
  obtain ⟨G,Z,R,hG,hGm,hZ,hR,hZY,hRS,hReg⟩ :=
    Kyprianou.Ch06.markedKilledLadderRegenerationNatural P F X L hX hLocal hM
  obtain ⟨H,hH,hHm,hY,hS,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration P G hG hGm Z Y R S hZ hR hZY hRS hReg
  have hYm (r : NNReal) : Measurable (Y r) := (hY r).mono (hHm r) le_rfl
  have h0 := (positiveInitialMarkMakesActualLadderStartAtZeroV1 P X L hX hM).mono
    (fun _ h => h.2)
  have hShape := finiteInverseAllLabelsLadderIsCadlagMonotoneV1 P X L hX hfin
  have hm : ∀ᵐ w ∂P, Monotone (fun r => (Y r w).1) ∧
      Monotone (fun r => (Y r w).2) :=
    hShape.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have hc := hShape.mono (fun _ h => h.2.2)
  obtain ⟨hS,hI⟩ := portableMarkedFiniteLadderJointIncrementsV1 P F X L hX hLocal hM hfin
  exact ⟨hYm,h0,hm,hS,hI,hc⟩
