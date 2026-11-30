-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.universalFirstRecordProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:35.05052+00:00
-- url     : https://prove2.me/submissions/3bbb440b-e78a-4f23-9b25-82ee51bb00aa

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
import Theorems.hex_32.hex_ae.Thm_Kyprianou_Ch04_exercise49StoppedDeficitFutureProductV1
import Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch05_WorkerG_restrictedMapOfPreimage

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ w, IsCadlag (fun t => X t w))
    (F : Measure ℝ) (r : ENNReal)
    (c : (NNReal → ℝ) → WithTop NNReal)
    (j : (NNReal → ℝ) → ℝ) (R : (NNReal → ℝ) → (NNReal → ℝ))
    (hcm : Measurable c) (hjm : Measurable j) (hRm : Measurable R)
    (hMaps : ∀ z : NNReal → ℝ, z 0 = 0 →
      (∀ t, ContinuousWithinAt z (Ici t) t) →
      c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ z t < 0} ∧
      j z = -z ((c z).untopD 0) ∧
      R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0))
    (hFirst : let τ : Ω → WithTop NNReal := fun w =>
                sInf {v : WithTop NNReal | ∃ t : NNReal, v = ↑t ∧ 0 < t ∧ X t w < 0}
              (P.restrict {w | τ w ≠ ⊤}).map
                (fun w => -X ((τ w).untopD 0) w) = r • F) :
    let μ := P.map (fun w t => X t w)
    (μ.restrict {z | c z ≠ ⊤}).map (fun z => (j z,R z)) = (r • F).prod μ := by
  let V : Ω → (NNReal → ℝ) := fun w t => X t w
  let τ : Ω → WithTop NNReal := c ∘ V
  let f : Ω → NNReal := fun w => (τ w).untopD 0
  have hv : Measurable V := measurable_pi_iff.mpr hm
  have ht : Measurable τ := hcm.comp hv
  have hf : Measurable f := (WithTop.measurable_untopD 0).comp ht
  have hAt (w : Ω) := hMaps (V w) (congrFun hX.start_zero w) (fun t => (hc w t).1)
  have hτ (w : Ω) : τ w = sInf {v : WithTop NNReal | ∃ t : NNReal,
      v = ↑t ∧ 0 < t ∧ X t w < 0} := (hAt w).1
  have he (w : Ω) (hw : τ w ≠ ⊤) : τ w = (f w : WithTop NNReal) := by
    change τ w = ↑((τ w).untopD 0)
    cases h : τ w with
    | top => exact (hw h).elim
    | coe t => rfl
  have hprod := Kyprianou.Ch04.exercise49StoppedDeficitFutureProductV1
    P X hX hm hc τ hτ ht f hf he
  have hFirst' : (P.restrict {w | τ w ≠ ⊤}).map
      (fun w => -X (f w) w) = r • F := by
    have hτeq : τ = fun w => sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ X t w < 0} := funext hτ
    simpa only [f,hτeq] using hFirst
  let C : Set (NNReal → ℝ) := {z | c z ≠ ⊤}
  have hC : MeasurableSet C := (hcm (measurableSet_singleton ⊤)).compl
  have hRestr := Kyprianou.Ch05.WorkerG.restrictedMapOfPreimage P univ V hv C hC
  rw [univ_inter, Measure.restrict_univ] at hRestr
  change ((P.map V).restrict C).map (fun z => (j z,R z)) = _
  rw [← hRestr, Measure.map_map (hjm.prodMk hRm) hv]
  have heq : (fun z => (j z,R z)) ∘ V =
      fun w => (-X (f w) w, fun u => X (f w+u) w-X (f w) w) := by
    funext w
    exact Prod.ext (hAt w).2.1 (hAt w).2.2
  rw [heq]
  change (P.restrict {w | τ w ≠ ⊤}).map _ = _
  rw [hprod,hFirst']
