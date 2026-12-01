-- Prove2me | solution 1 for Kyprianou.Ch06.twoCumulativeZeroCountsIndependentOfArbitraryOutsideCountVector
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:06:33.761603+00:00
-- url     : https://prove2.me/submissions/d929386d-62c2-4676-9b46-cf86116d264a

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_34.hex_ae.Thm_Kyprianou_Ch06_twoZeroCountsIndependentOfArbitraryOutsideCountVector
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A B D : Set E)
    (hA : MeasurableSet A) (hFA : n A < ⊤)
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤)
    (hBA : B ⊆ A) (hDA : D ⊆ A)
    (m : Nat) (times : Fin m → NNReal)
    (C : Fin m → Set E) (counts : Fin m → Nat)
    (hC : ∀ i, MeasurableSet (C i) ∧
      C i ⊆ Aᶜ ∧ n (C i) < ⊤)
    (s t : NNReal) :
    P {omega |
      N omega s B = 0 ∧ N omega t D = 0 ∧
      (∀ i : Fin m, N omega (times i) (C i) = counts i)} =
    P {omega |
      N omega s B = 0 ∧ N omega t D = 0} *
    P {omega |
      ∀ i : Fin m, N omega (times i) (C i) = counts i} := by
  have h0 : ∀ᵐ ω ∂P, ∀ A : Set E, N ω 0 A = 0 := hPPP.2.1.mono (fun _ h => h.1)
  have e1 : {omega | N omega s B = 0 ∧ N omega t D = 0 ∧
      (∀ i : Fin m, N omega (times i) (C i) = counts i)} =ᵐ[P]
      {omega | N omega s B - N omega 0 B = 0 ∧ N omega t D - N omega 0 D = 0 ∧
      (∀ i : Fin m, N omega (times i) (C i) = counts i)} := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [h0] with ω hω
    simp only [Set.mem_setOf_eq, hω, Nat.sub_zero]
  have e2 : {omega | N omega s B = 0 ∧ N omega t D = 0} =ᵐ[P]
      {omega | N omega s B - N omega 0 B = 0 ∧ N omega t D - N omega 0 D = 0} := by
    refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [h0] with ω hω
    simp only [Set.mem_setOf_eq, hω, Nat.sub_zero]
  rw [measure_congr e1, measure_congr e2]
  exact Kyprianou.Ch06.twoZeroCountsIndependentOfArbitraryOutsideCountVector P n N hPPP A B D
    hA hFA hB hD hBD hFB hFD hBA hDA m times C counts hC s t

