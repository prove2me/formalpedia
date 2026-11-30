-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.finiteLiveRecordIndex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:24.795132+00:00
-- url     : https://prove2.me/submissions/b3a570f5-8ada-4549-8038-56c1eb39c57c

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
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ENNReal) (hr : r < 1)
    (D : ℕ → Set Ω) (hD0 : D 0 = univ) (hAnti : Antitone D)
    (hMass : ∀ n, P (D n) = r^n) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ n, w ∈ D n ↔ n ≤ N := by
  classical
  have hz : P (⋂ n, D n) = 0 := by
    have hle (n : ℕ) : P (⋂ i, D i) ≤ r^n := by
      rw [← hMass n]
      exact measure_mono (iInter_subset D n)
    exact le_antisymm (ge_of_tendsto
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Eventually.of_forall hle)) zero_le
  have hae : ∀ᵐ w ∂P, ∃ n, w ∉ D n := by
    rw [ae_iff]
    have hs : {w : Ω | ¬ ∃ n, w ∉ D n} = ⋂ n, D n := by
      ext w
      simp
    rw [hs]
    exact hz
  filter_upwards [hae] with w hw
  let k := Nat.find hw
  have hk : w ∉ D k := Nat.find_spec hw
  have hkpos : 0 < k := by
    by_contra! hh
    have he : k = 0 := Nat.eq_zero_of_le_zero hh
    rw [he, hD0] at hk
    exact hk (mem_univ w)
  refine ⟨k-1, fun n => ⟨?_, ?_⟩⟩
  · intro hn
    by_contra! hh
    have hkn : k ≤ n := by omega
    exact hk (hAnti hkn hn)
  · intro hn
    by_contra hnot
    exact Nat.find_min hw (by omega : n < k) hnot
