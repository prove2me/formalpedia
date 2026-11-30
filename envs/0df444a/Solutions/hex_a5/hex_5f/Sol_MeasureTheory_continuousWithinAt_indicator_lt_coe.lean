-- Prove2me | solution 1 for MeasureTheory.continuousWithinAt_indicator_lt_coe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:35:58.212522+00:00
-- url     : https://prove2.me/submissions/2bde866a-6851-46fe-9cde-1e89af43006a

import Theorems.hex_fe.hex_1e.Thm_MeasureTheory_continuousWithinAt_indicator_coe_le
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Greg Neustroev, Shehzad Hathi
-/

/-!
# Progressively Measurable σ-algebra

This file defines the progressively measurable σ-algebra associated to a filtration, as well as the
notion of predictable processes. We prove that predictable processes are progressively measurable
and adapted. We also give an equivalent characterization of predictability for discrete processes.

## Main definitions

* `Filtration.rightCont`: The right continuation of a filtration.
* `Filtration.Predictable`: The predictable σ-algebra associated to a filtration.
* `Filtration.IsPredictable`: A process is predictable if it is measurable with respect to the
  predictable σ-algebra.

## Main results

* `Filtration.IsPredictable.progMeasurable`: A predictable process is progressively measurable.
* `Filtration.IsPredictable.measurable_succ`: `u` is a discrete predictable process iff
  `u (n + 1)` is `𝓕 n`-measurable and `u 0` is `𝓕 0`-measurable.
* `MeasureTheory.StronglyAdapted.isPredictable_of_leftContinuous`: A left-continuous adapted
  process is predictable if the index set is `DenselyOrdered`.

## Implementation note

To avoid requiring a `TopologicalSpace` instance on `ι` in the definition of `rightCont`,
we endow `ι` with the order topology `Preorder.topology` inside the definition.
Say you write a statement about `𝓕₊` which does not require a `TopologicalSpace` structure on `ι`,
but you wish to use a statement which requires a topology (such as `rightCont_def`).
Then you can endow `ι` with the order topology by writing
```lean
  letI := Preorder.topology ι
  haveI : OrderTopology ι := ⟨rfl⟩
```

## Notation

* Given a filtration `𝓕`, its right continuation is denoted `𝓕₊` (type `₊` with `;_+`).
-/


open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

open MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/- a 'rounded down' function is predictable -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [DenselyOrdered ι]

omit [OrderBot ι] [SecondCountableTopology ι] [DenselyOrdered ι] in

theorem solution {E : Type*} [TopologicalSpace E] [Zero E]
    (c : WithTop ι) (x : E) (a : ι) :
    ContinuousWithinAt ({t : ι | c < (t : WithTop ι)}.indicator fun _ ↦ x) (Iio a) a := by
  by_cases ha : c < (a : WithTop ι)
  · refine ContinuousAt.continuousWithinAt ?_
    have h_open : IsOpen {t : ι | c < (t : WithTop ι)} :=
      isOpen_lt continuous_const WithTop.continuous_coe
    refine (continuousAt_const (y := x)).congr ?_
    filter_upwards [h_open.mem_nhds ha] with t ht
    simp [ht]
  · refine (continuousWithinAt_const (b := (0 : E))).congr (fun t ht ↦ ?_) ?_
    · have ht' : ¬ c < (t : WithTop ι) :=
        fun h ↦ ha (h.trans (WithTop.coe_lt_coe.2 (mem_Iio.1 ht)))
      simp [ht']
    · simp [ha]
