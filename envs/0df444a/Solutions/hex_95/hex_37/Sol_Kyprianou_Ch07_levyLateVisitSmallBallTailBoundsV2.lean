-- Prove2me | solution 1 for Kyprianou.Ch07.levyLateVisitSmallBallTailBoundsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:43:27.174288+00:00
-- url     : https://prove2.me/submissions/fafba170-ca6c-421a-b4ba-f35f580554c3

import Theorems.hex_e6.hex_cc.Thm_Kyprianou_Ch07_completedLawsGiveDeterministicRestartV2
import Theorems.hex_55.hex_f6.Thm_Kyprianou_Ch07_rightContinuousSmallBallProbabilitiesApproachOneV2
import Theorems.hex_59.hex_b4.Thm_Kyprianou_Ch07_finiteGridVisitTailBoundFromRestartV2
import Theorems.hex_3e.hex_ed.Thm_Kyprianou_Ch07_countableVisitBoundFromFiniteSortedTestsV2
import Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch07_rightContinuousVisitsReadOnDenseTimesV2
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Kyprianou.Ch07

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : ℝ) (_ha : 0 < a) (hab : a < b) :
    ∃ (p : ℕ → ENNReal) (δ : ℕ → NNReal),
      (⨆ j, p j) = 1 ∧ (∀ j, 0 < δ j) ∧
      ∀ j k : ℕ,
        p j * P {w | ∃ t : NNReal, (k : NNReal) ≤ t ∧ |X t w| < a} ≤
          P {w | (δ j : ENNReal) ≤
            ∫⁻ t : ℝ in Ici (k : ℝ), if |X t.toNNReal w| < b then 1 else 0} := by
  let E := NullMeasurableSpace Ω P
  let Q : Measure E := P.completion
  letI : IsProbabilityMeasure Q := ⟨by
    change P Set.univ = 1
    exact measure_univ⟩
  obtain ⟨Y,F,hAdapt,hYX,h0,hRC,hDet⟩ := completedLawsGiveDeterministicRestartV2 P X hX
  have hmY (t : NNReal) : Measurable (Y t) := (hAdapt t).mono (F.le t) le_rfl
  let q : ℕ → NNReal := TopologicalSpace.denseSeq NNReal
  have hq : Dense (Set.range q) := TopologicalSpace.denseRange_denseSeq NNReal
  obtain ⟨δ,C,hd,hC,hStay,hP⟩ :=
    rightContinuousSmallBallProbabilitiesApproachOneV2 Q Y hmY h0 hRC q hq (b-a) (sub_pos.mpr hab)
  let p (j : ℕ) := Q {w | (fun u => Y u w) ∈ C j}
  refine ⟨p,δ,hP,hd,?_⟩
  intro j k
  let T : NNReal := (k : NNReal)
  let H (t : NNReal) : Set E := {w | |Y t w| < a}
  let G : Set E := {w | (δ j : ENNReal) ≤
    ∫⁻ t : ℝ in Ici (T : ℝ), if |Y t.toNNReal w| < b then 1 else 0}
  have hfin :
    ∀ (n : ℕ) (grid : Fin n → NNReal), StrictMono grid → (∀ i, T ≤ grid i) →
      p j * Q {w | ∃ i, w ∈ H (grid i)} ≤ Q G := by
    intro n grid hmono hT
    exact finiteGridVisitTailBoundFromRestartV2 Q F Y hAdapt hRC hDet T (δ j) a b (C j)
      (hC j) (fun f hf hc => (hStay j f hf).mp hc) n grid hmono hT
  have hH (t : NNReal) : MeasurableSet (H t) := measurableSet_lt (hmY t).abs measurable_const
  have hh := countableVisitBoundFromFiniteSortedTestsV2 Q q H T (p j) (Q G) hH hfin
  have hU : Q {w | ∃ t ≥ T, |Y t w| < a} = Q {w | ∃ i : ℕ, T ≤ q i ∧ w ∈ H (q i)} :=
    measure_congr (rightContinuousVisitsReadOnDenseTimesV2 Q Y hRC q hq T a)
  rw [← hU] at hh
  have hXU : Q {w | ∃ t ≥ T, |Y t w| < a} = P {w | ∃ t ≥ T, |X t w| < a} := by
    change Q {w | ∃ t ≥ T, |Y t w| < a} = Q {w | ∃ t ≥ T, |X t w| < a}
    apply measure_congr
    filter_upwards [hYX] with w hw
    change ∀ t, Y t w = X t w at hw
    change (∃ t ≥ T, |Y t w| < a) = (∃ t ≥ T, |X t w| < a)
    simp only [hw]
  have hXG : Q G = P {w | (δ j : ENNReal) ≤
    ∫⁻ t : ℝ in Ici (k : ℝ), if |X t.toNNReal w| < b then 1 else 0} := by
    change Q G = Q {w | (δ j : ENNReal) ≤
      ∫⁻ t : ℝ in Ici (T : ℝ), if |X t.toNNReal w| < b then 1 else 0}
    apply measure_congr
    filter_upwards [hYX] with w hw
    change ∀ t, Y t w = X t w at hw
    change ((δ j : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ), if |Y t.toNNReal w| < b then 1 else 0) =
       ((δ j : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ), if |X t.toNNReal w| < b then 1 else 0)
    simp only [hw]
  rw [hXU,hXG] at hh
  exact hh


